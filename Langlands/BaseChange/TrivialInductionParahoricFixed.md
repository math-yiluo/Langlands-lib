# Parahoric fixed vectors of induction from a trivial parabolic

Let \(F\) be a nonarchimedean local field with an irreducible element
\(\varpi\) of its valuation ring, let \(n = m + 1\) be a positive rank, and
let \(B\) and \(C\) be ordered block shapes of \(n\).
`trivialInductionParahoricFixed` takes the unnormalized smooth induction
of the trivial representation of the standard parabolic \(P_B\) of
\(GL_n(F)\), on which \(GL_n(F)\) acts by right translation. It
identifies the fixed space of the standard parahoric \(J_C\) with the
complex functions on the minimal representatives for the two block Weyl
subgroups.

The calculation is motivated by the Steinberg calculation in
Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 9 (printed p. 874). The Weyl
representatives are those of the parabolic and parahoric double cosets in
IV 3 (i) (printed p. 863). The summands of V 9 are not the representations
treated here. They are the normalized inductions of the positive
half-modulus \((\delta_P^G)^{1/2}\). With the induction convention of V 4
(printed pp. 868–869), their function models have covariance by the full
modulus \(\delta_P^G\). The induction here has trivial covariance. The
modulus is trivial on each intersection of \(P_B\) with a conjugate of
the compact group \(J_C\). For this reason the same double cosets index
the fixed vectors of both models, with scalar fibers. Only the trivial
covariance is formalized here.

The proof lifts the finite double-coset representatives to the integral
subgroup and applies `inducedFixedVectorTransversal`. Each fiber in the
resulting product is the fixed space of the trivial inducing
representation under an intersection subgroup, so its underlying space is
the full scalar line.

`finrank_trivialInduction_parahoricFixed` gives the resulting dimension as
the number of these minimal representatives.
