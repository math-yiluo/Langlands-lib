# Comparing relative constants by transport of pinnings

For the descent step in Waldspurger §5.4, take the relative constant of
`DiagramRelative` for a matching torus with the shifted geometric coroot
formula. `Placement.PinnedData` records the common geometric and dual
inputs of a signed model, transports of the two pairs of normalizer words,
the expansion of both Weil lifts, the adapted root arguments, the norm
values and the group and Lie coroot formulas. The group formula uses
`b.special`, so the type three change in `DiagramErrata` must be accounted
for when supplying the geometric representative.

`boundaries` uses the geometric change of conjugator on the point side
and the dual change times the asymmetric Weil shift on the parameter
side. They solve the four equations of `DiagramSignedModel`. The Lie
inverse cochain and the geometric cochain are locally constant, hence the
relative cochain is regular. With the sign hypotheses and continuity of
the Weil map, `represents` lifts these equations to the full complexes.

`Pairings` requires the adjointness diagrams on the support and the two
adjointness diagrams for the complementary enlargement. `relative` first
applies the calculation of `DiagramReduction` on the support, assuming
trivial asymmetric characters. The two point lifts preserve the pairing
by the complementary adjointness diagrams. The boundary equations now
identify the full pairing with the reference value of the signed model.
Thus the relative constant equals the inverse reference value, viewed in
$\mathbb C$. This proof uses the given transports and pairings. To deduce
normalization one still needs a reference with known value and a common
model for the tori being compared.
