# Compact Levi and split actions on covered Jacquet modules

For a minimal parabolic pair, `coverJacquetCompactAction` gives the lifted compact
Levi action on the nilradical coinvariants of the compact-finite smooth vectors.
`coverJacquetSplitAction` gives the real-linear action of the split Lie algebra
by complex-linear endomorphisms of the same quotient.

These are the compact and split parts of the Jacquet action in Wallach,
*Real Reductive Groups I*, §3.8. The Lie algebra action is transported through
the differential of the finite central covering homomorphism. The transported
adjoint covariance shows that the compact Levi preserves the nilradical span.
For a split Lie algebra element, the bracket identity shows that its action
preserves the span because its bracket with the nilradical stays in the
nilradical. The split Lie algebra is abelian, and the compact Levi fixes it
under conjugation. These two identities descend to the quotient as
`commute_coverJacquetSplitAction` and `commute_coverJacquetSplitAction_compact`.
