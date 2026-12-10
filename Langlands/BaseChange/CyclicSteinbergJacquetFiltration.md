# The table filtration of the cyclic Steinberg Jacquet module

`CyclicSteinbergJacquetFiltrationStatement` gives a finite filtration of `jacquetInductionFunctor` evaluated at the smooth tensor of the centered Steinberg twists. Its successive quotients are indexed by all minimal double-coset representatives, each occurring once. The quotient for a representative is the product of the normalized target block inductions of the transported Steinberg cuts.

This is the geometric-lemma filtration used in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires. Un lemme fondamental*, Canadian Journal of Mathematics 43 (1991), III.5, p. 861. The Lean proof evaluates `padicGeometricLemma` on that tensor. The equality of the actual refined Levi subgroups identifies its refinements with the table refinements. The natural graded isomorphisms then compose with `steinbergGeometricPieceEquiv` to identify the quotients.
