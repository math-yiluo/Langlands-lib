# Signs in the composition and normalization of orthogonal operators

This module derives rules for transferring operator identities in the
component description of the full even orthogonal induction of AGIKMS
(arXiv:2410.13504v3, §§1.2–1.3, 1.7 and Appendix A.6).

`Component.ActsOnCharts c s T N` means that the restriction of `N F`
to chart $b$ is $T$ applied to the restriction of $F$ to chart $b+s$,
with addition modulo two. The source and target can each have either
two independent charts or a reflection law. `acts_lift` realizes this
relation with sign zero. For `acts_liftOuter` the sign is one and the
map on special sections includes the source transport `translateByτ`
before the special intertwiner. Both use the corresponding restriction
formula. In a source graph with `Reflection`, `absorb` incorporates a
chart swap in the special map by precomposition with `twist`.

The identity has sign zero. Composition adds signs by substitution of
the two restriction formulas. Scalar multiplication preserves sign,
as does addition of maps with equal signs. By joint injectivity of
restrictions, equality of special maps at the same sign implies equality
of their full maps. For `eq_iff`, assume the source carries a valid
reflection whenever its law is present. Restriction to chart zero is
then surjective by the graph equivalence or by extension with two equal
charts. Testing the full equality on chart $s$ recovers equality of the
special maps. In particular `product_iff` transfers a product identity
with any complex scalar in both directions when the comparison map has
the sum of the two signs.

For a complex line of parameters with `FlatAt` at every point on both
sides, `chartRegularity_lift` and `chartRegularity_liftOuter` take two
compatible families. Assume scalar meromorphic tests on the given set
for the unnormalized family, scalar continuity tests at zero for the
normalized family, and the specified normalization identity eventually
in the punctured neighborhood of zero. Applying the corresponding
`tested_lift` or `tested_liftOuter` to each test and transporting the
scalar relation gives `ChartRegularity` of the full families. This does
not require a value of the normalization identity at zero.
