# Proof of the component calculation at a cameral lift

The theorem `cameralComponents` proves `CameralComponentsStatement`, the
component calculation of Ngô, §3.9, at a geometric generic lift of an arc in
the Chevalley base with nonzero discriminant. Most of the work is in the
auxiliary theorem `cameralComponentResult`, which establishes
`CameralComponentResult` for one lift.

## From a branch to the geometric component sequence

`cameralComponentResult` starts with a smooth affine commutative group on
the disc and a comparison with the fixed Weil points of the cameral cover that
becomes an isomorphism over the fraction field. The cameral normalization
theorem gives freeness and rank of the cover and étaleness on the generic
fibre. Normalization preserves the generic fibre, and extension of scalars
preserves the rank. Good characteristic makes the Weyl group order invertible
(`weylOrderUnit`).

Choose the branch and the homomorphism of `cameralLoopQuotient` together.
`cameralSplitting` gives the free orbit and the Galois calculation on this
branch. Apply `cameralNaturalityAtPoint` there for the two transport formulas.
The conclusion of `cameralLoopQuotient` for the given group says that the
generic comparison is bijective on loops, and that the composite homomorphism
is surjective with kernel the integral sections with neutral reduction.
These are exactly the hypotheses on the homomorphism in
`normalizedComponentSequence`, which is applied with the twisted torsor
theorem `twistedTorsorStatement` to give `HasNormalizedComponents`.

## The statement

For `cameralComponents`, the group is the pullback along the arc of the given
representation of the root functor; smoothness and affineness pass to the
pullback. `isIso_arcRootComparison` supplies the generic isomorphism, and the
cameral normalization theorem the finiteness of the cameral algebra. The
regular arc monodromy theorem `cameralMonodromyOfRegularArc` gives the
existence of a lift and the free transitive orbit property for any lift, so
`cameralComponentResult` applies to each of them.
