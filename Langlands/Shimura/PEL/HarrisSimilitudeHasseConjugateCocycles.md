# Triviality of conjugate Harris similitude cocycles

`HarrisSimilitudeConjugateCocyclesStatement` concerns two cocycles of the
rational Harris similitude group on a finite Galois cover of \(\mathbb Q\).
Suppose one is trivial and the other is locally trivial. If a single
rational algebra unit conjugates the first cocycle's unit coordinates to the
second's and their multiplier coordinates agree, then the second is trivial.

`harrisSimilitudeCocycle_isTrivial_of_conjugate` conjugates the first
cocycle's unit primitive and keeps its multiplier primitive. The resulting
primitives descend a symmetric Gram unit. Invariance of the reduced norm
under conjugation and its compatibility with the involution give reduced
norm one for this unit.

Triviality at the real completion gives a real Gram factor up to a nonzero
real multiplier \(c\). Evaluating its reduced norm at a complex embedding
shows that \(c^n>0\), where \(n\) is the degree of the central simple algebra.
Multiplication by the rational sign of \(c\) makes the real multiplier positive
and preserves reduced norm one. A positive square root now gives a real
isometry factor. The finite-place norm conditions in
`numberFieldLandherr_of_finiteNorm` hold with witness \(1\), so Landherr's
theorem gives a rational isometry factor for the signed Gram unit. Restoring
the sign gives a rational similitude factor and hence triviality of the
second cocycle.

This reduced-norm argument supplies the ambient triviality comparison used
in the regular Harris stable classes.
