# The inversion correction for a point in the pinned cell

`PinnedTransition.correction_of_cellLift` gives the reduced word formula
of `KostantCorrection` when a lift from the pinned cell has already been
specified. It requires invertibility of the Weyl order and of each scaling
coefficient. For a Cartan point \(z\), let \(C\) be such a lift and let
\(C'\) be any normalized lift to the same target from the Cartan point
whose coordinates are precomposed by \(w\). Then for every reduced word
\(l\) of \(w\),
\[
C^{-1}C'=\left(\prod_{\alpha>0,\ w^{-1}\alpha<0}
\alpha^\vee(\alpha(z))\right)\dot w_l.
\]
The lift \(\dot w_l\) is the ordered product of `simpleLift` for the
specified root maps. This is a deduction from the cell transition
`PinnedTransition.reflect`, the identification `PinnedWord.simpleLift_eq`
and `normalized_unique`. Indeed conjugation by a word sends a coroot to
its Weyl translate. Appending a simple reflection to a reduced prefix
adds one positive root to the inversion set, so the new factor is exactly
the torus part of the simple step moved through that prefix. Induction
gives the indicated lift and normalized uniqueness identifies it with
\(C'\).

`LocalLevi.correctedPermutation` composes the pinned Galois permutation
on root indices with a Weyl element acting on the left.
For an ordinary local Lie family and a representative \(Z\) of a regular
parameter, `LocalLieFamily.pinned_correction` takes the inverse lift as
one diagonalizer \(g\) with Cartan coordinates from \(Z\). Each inertia
element fixing all the values of \(Z\) fixes \(g\). For every Galois
element \(\sigma\) there is a Weyl element \(w\) such that
\(g\,\sigma(g)^{-1}\) is the image of the displayed correction for every
reduced word of \(w\). On root values, \(\sigma\) acts by the pinned
permutation followed by \(w\). In fact the Galois translate of the lift is
normalized, and the invariant polynomials give a Weyl translate of its
Cartan source. The coordinate formula follows by applying this relation
to the root linear forms. For inertia fixing \(Z\), the two sources agree
and uniqueness applies directly.

This retains the torus factors needed for the small discriminant cases in
Halleck-Dubé, Lemmas 16.20–16.21, pp. 158–160. No hypothesis that all root
values are units is made here.
