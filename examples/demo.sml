(* demo.sml - build a few Boolean functions over 3 variables with a shared BDD
   manager and report satisfying-assignment counts, canonicity, and node
   sharing.  Deterministic: identical output on every run and both compilers. *)

structure D = Bdd

val m = D.manager 3
val x1 = D.mkVar m 1
val x2 = D.mkVar m 2
val x3 = D.mkVar m 3

fun row (name, b) =
  print ("  " ^ name ^ String.substring ("            ", 0,
                                          Int.max (0, 12 - String.size name))
         ^ "satCount = " ^ Int.toString (D.satCount m b)
         ^ ", nodes = " ^ Int.toString (D.size m b) ^ "\n")

val () = print "BDDs over variables x1, x2, x3 (one shared manager):\n"
val () = row ("x1", x1)
val () = row ("x1 & x2", D.bddAnd m x1 x2)
val () = row ("x1 | x2", D.bddOr m x1 x2)
val () = row ("x1 ^ x2", D.bddXor m x1 x2)
val () = row ("majority", D.bddOr m (D.bddAnd m x1 x2)
                            (D.bddOr m (D.bddAnd m x1 x3) (D.bddAnd m x2 x3)))

val () = print "\nComplement laws (canonical):\n"
val () = print ("  x1 & !x1 = bddFalse : "
                ^ Bool.toString (D.equal (D.bddAnd m x1 (D.bddNot m x1)) D.bddFalse) ^ "\n")
val () = print ("  x1 | !x1 = bddTrue  : "
                ^ Bool.toString (D.equal (D.bddOr m x1 (D.bddNot m x1)) D.bddTrue) ^ "\n")

val () = print "\nCanonicity -- (x1&x2)|(x1&!x2) is the same node as x1:\n"
val rebuilt = D.bddOr m (D.bddAnd m x1 x2) (D.bddAnd m x1 (D.bddNot m x2))
val () = print ("  equal? " ^ Bool.toString (D.equal rebuilt x1)
                ^ "  (ids " ^ Int.toString rebuilt ^ " = " ^ Int.toString x1 ^ ")\n")

val () = print "\nanySat of (x1 & x2 & x3):\n"
val () =
  case D.anySat m (D.bddAnd m (D.bddAnd m x1 x2) x3) of
    NONE => print "  unsatisfiable\n"
  | SOME a => print ("  ["
        ^ String.concatWith ", "
            (List.map (fn (v, b) => "x" ^ Int.toString v ^ "=" ^ Bool.toString b) a)
        ^ "]\n")
