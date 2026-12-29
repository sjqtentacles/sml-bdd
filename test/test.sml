(* Tests for sml-bdd: reduced ordered BDDs with a hash-consing manager.

   Reference vectors:
     - x AND NOT x  = bddFalse;  x OR NOT x = bddTrue
     - satCount (x1 OR x2) over 2 vars = 3
     - canonicity: two constructions of the same function share one node id. *)

structure Tests =
struct
  open Harness
  structure D = Bdd

  (* the index carried by the Var exception a thunk raises, if it does *)
  fun varRaised f = (ignore (f ()); NONE) handle D.Var i => SOME i

  fun runAll () =
    let
      (* a 2-variable manager and a 3-variable manager *)
      val m2 = D.manager 2
      val x1 = D.mkVar m2 1
      val x2 = D.mkVar m2 2

      val m3 = D.manager 3
      val y1 = D.mkVar m3 1
      val y2 = D.mkVar m3 2
      val y3 = D.mkVar m3 3

      val () = section "terminals"
      val () = check    "isTautology bddTrue"      (D.isTautology D.bddTrue)
      val () = check    "isContradiction bddFalse"  (D.isContradiction D.bddFalse)
      val () = checkBool "true <> false"            (false, D.equal D.bddTrue D.bddFalse)
      val () = checkInt  "satCount true /2"         (4, D.satCount m2 D.bddTrue)
      val () = checkInt  "satCount false /2"        (0, D.satCount m2 D.bddFalse)
      val () = checkInt  "size of terminal"         (1, D.size m2 D.bddTrue)
      val m0 = D.manager 0
      val () = checkInt  "satCount true /0 = 1"     (1, D.satCount m0 D.bddTrue)
      val () = checkInt  "satCount false /0 = 0"    (0, D.satCount m0 D.bddFalse)

      val () = section "variables"
      val () = checkInt  "satCount x1 /2"   (2, D.satCount m2 x1)
      val () = checkInt  "satCount x1 /3"   (4, D.satCount m3 y1)
      val () = checkBool "x1 not a constant" (false, D.isTautology x1)
      val () = checkInt  "size x1"          (3, D.size m2 x1)  (* x1 node + 2 terminals *)
      val () = checkRaises "mkVar 0 out of range" (fn () => D.mkVar m2 0)
      val () = checkRaises "mkVar 3 out of range" (fn () => D.mkVar m2 3)

      val () = section "complement laws"
      val () = check "x AND NOT x = false"
                 (D.equal (D.bddAnd m2 x1 (D.bddNot m2 x1)) D.bddFalse)
      val () = check "x OR NOT x = true"
                 (D.equal (D.bddOr m2 x1 (D.bddNot m2 x1)) D.bddTrue)
      val () = check "NOT NOT x = x"
                 (D.equal (D.bddNot m2 (D.bddNot m2 x1)) x1)
      val () = checkInt "satCount NOT x1 /2" (2, D.satCount m2 (D.bddNot m2 x1))

      val () = section "connectives: satCount over 3 vars"
      val () = checkInt "x1 AND x2"  (2, D.satCount m3 (D.bddAnd m3 y1 y2))
      val () = checkInt "x1 OR x2"   (6, D.satCount m3 (D.bddOr  m3 y1 y2))
      val () = checkInt "x1 XOR x2"  (4, D.satCount m3 (D.bddXor m3 y1 y2))
      val () = checkInt "x1 IMP x2"  (6, D.satCount m3 (D.bddImp m3 y1 y2))
      val () = checkInt "x1 IFF x2"  (4, D.satCount m3 (D.bddIff m3 y1 y2))
      val () = checkInt "x1 AND x2 AND x3"
                 (1, D.satCount m3 (D.bddAnd m3 (D.bddAnd m3 y1 y2) y3))

      val () = section "spec vector: satCount (x1 OR x2) over 2 vars = 3"
      val () = checkInt "= 3" (3, D.satCount m2 (D.bddOr m2 x1 x2))

      val () = section "self laws"
      val () = check "x XOR x = false" (D.equal (D.bddXor m2 x1 x1) D.bddFalse)
      val () = check "x XOR NOT x = true"
                 (D.equal (D.bddXor m2 x1 (D.bddNot m2 x1)) D.bddTrue)
      val () = check "x IFF x = true"  (D.equal (D.bddIff m2 x1 x1) D.bddTrue)
      val () = check "x AND x = x"     (D.equal (D.bddAnd m2 x1 x1) x1)
      val () = check "true IMP x = x"  (D.equal (D.bddImp m2 D.bddTrue x1) x1)
      val () = check "x IMP true = true"
                 (D.equal (D.bddImp m2 x1 D.bddTrue) D.bddTrue)

      val () = section "De Morgan (structural equality)"
      val () = check "NOT(x AND y) = NOT x OR NOT y"
                 (D.equal (D.bddNot m2 (D.bddAnd m2 x1 x2))
                          (D.bddOr m2 (D.bddNot m2 x1) (D.bddNot m2 x2)))
      val () = check "NOT(x OR y) = NOT x AND NOT y"
                 (D.equal (D.bddNot m2 (D.bddOr m2 x1 x2))
                          (D.bddAnd m2 (D.bddNot m2 x1) (D.bddNot m2 x2)))

      val () = section "canonicity"
      (* two different constructions of x1 yield the *same* node id *)
      val build = D.bddOr m2 (D.bddAnd m2 x1 x2) (D.bddAnd m2 x1 (D.bddNot m2 x2))
      val () = check    "(x&y)|(x&!y) = x"   (D.equal build x1)
      val () = checkBool "...same id"         (true, build = x1)
      val a = D.bddAnd m2 x1 x2
      val b = D.bddAnd m2 x1 x2
      val () = checkBool "rebuilt AND shares id" (true, a = b)
      val () = check "ite f g g = g" (D.equal (D.ite m2 x1 x2 x2) x2)
      val () = check "ite true g h = g" (D.equal (D.ite m2 D.bddTrue x1 x2) x1)

      val () = section "restrict / exists / forall"
      val and12 = D.bddAnd m2 x1 x2
      val () = check "restrict (x&y) x1:=T = y"
                 (D.equal (D.restrict m2 and12 1 true) x2)
      val () = check "restrict (x&y) x1:=F = false"
                 (D.equal (D.restrict m2 and12 1 false) D.bddFalse)
      val () = check "exists x2. (x&y) = x"
                 (D.equal (D.exists m2 and12 2) x1)
      val () = check "forall x2. (x|y) = x"
                 (D.equal (D.forall m2 (D.bddOr m2 x1 x2) 2) x1)
      val () = check "exists x1. (x XOR y) = true"
                 (D.equal (D.exists m2 (D.bddXor m2 x1 x2) 1) D.bddTrue)

      val () = section "restrict / exists / forall: variable out of range"
      val () = check "restrict x3 over 2 vars raises Var 3"
                 (varRaised (fn () => D.restrict m2 x1 3 true) = SOME 3)
      val () = check "restrict of a terminal raises Var 3 too"
                 (varRaised (fn () => D.restrict m2 D.bddTrue 3 false) = SOME 3)
      val () = check "restrict x0 raises Var 0"
                 (varRaised (fn () => D.restrict m2 x1 0 true) = SOME 0)
      val () = check "exists x0 raises Var 0"
                 (varRaised (fn () => D.exists m2 x1 0) = SOME 0)
      val () = check "exists x3 raises Var 3"
                 (varRaised (fn () => D.exists m2 x1 3) = SOME 3)
      val () = check "forall x~1 raises Var ~1"
                 (varRaised (fn () => D.forall m2 x1 ~1) = SOME ~1)
      val () = check "forall x3 raises Var 3"
                 (varRaised (fn () => D.forall m2 x1 3) = SOME 3)

      val () = section "satCount beyond 32 bits"
      fun inf m f = IntInf.toString (D.satCountInf m f)
      val () = checkInt "satCount true /30 = 2^30"
                 (1073741824, D.satCount (D.manager 30) D.bddTrue)
      val () = checkString "satCountInf true /31 = 2^31"
                 ("2147483648", inf (D.manager 31) D.bddTrue)
      val () = checkString "satCountInf true /64 = 2^64"
                 ("18446744073709551616", inf (D.manager 64) D.bddTrue)
      val m32 = D.manager 32
      val () = checkString "satCountInf x32 /32 = 2^31"
                 ("2147483648", inf m32 (D.mkVar m32 32))
      val () = checkString "satCountInf false /64 = 0"
                 ("0", inf (D.manager 64) D.bddFalse)
      (* 2^31 - 1 = every assignment but one: fits a 32-bit int *)
      val m31 = D.manager 31
      val allTrue =
        List.foldl (fn (i, f) => D.bddAnd m31 (D.mkVar m31 i) f) D.bddTrue
          (List.tabulate (31, fn i => 31 - i))
      val () = checkInt "satCount (not (x1 & ... & x31)) = 2^31 - 1"
                 (2147483647, D.satCount m31 (D.bddNot m31 allTrue))

      val () = section "anySat"
      val () = checkBool "anySat false = NONE" (true, D.anySat m2 D.bddFalse = NONE)
      val () = check "anySat (x&y) = x1=T,x2=T"
                 (D.anySat m2 and12 = SOME [(1, true), (2, true)])
      val () = check "anySat x1 picks T then dont-care F"
                 (D.anySat m2 x1 = SOME [(1, true), (2, false)])
      val () = check "anySat true = all dont-care F"
                 (D.anySat m2 D.bddTrue = SOME [(1, false), (2, false)])

      val () = section "sharing / size"
      val () = checkInt "size (x&y) = 4" (4, D.size m2 and12)
      val () = checkInt "size false = 1" (1, D.size m2 D.bddFalse)
    in
      Harness.run ()
    end

  val run = runAll
end
