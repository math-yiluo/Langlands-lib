# Parahoric fixed vectors of induction from a trivial parabolic

The Steinberg calculation in Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, V 9
(printed p. 874), uses an alternating sum of parabolic inductions.
The Weyl representatives used here are those of the parabolic and
parahoric double cosets in IV 3 (i) (printed p. 863).

`trivialInductionParahoricFixed` takes the unnormalized smooth induction
of the trivial representation of \(P_B\). It identifies its \(J_C\)-fixed
space with scalar functions on the minimal representatives for the two
block Weyl subgroups. The proof lifts the finite double-coset
representatives to the integral subgroup and applies
`inducedFixedVectorTransversal`. Each fiber in the resulting product is
the fixed space of the trivial inducing representation under an
intersection subgroup, so its underlying space is the full scalar line.

`finrank_trivialInduction_parahoricFixed` gives the resulting dimension
as the number of these minimal representatives.
