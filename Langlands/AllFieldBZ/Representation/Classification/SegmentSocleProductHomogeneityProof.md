# Homogeneity from segment derivative formulas

`segmentSocleProductHomogeneity_of_derivatives` proves the homogeneity
proposition from the single-segment and highest product derivative formulas.
Positive ambient degree makes the segment family nonempty. The one-block
case uses the vanishing away from the cuspidal rank in Theorem 3.5 and
exactness to show that every nonzero mirabolic subrepresentation has that
rank as its level. For a longer family, induction in stages splits off the
first block and the endpoint condition passes to the tail.

The induction uses `mirabolicProductRestriction` for the two-orbit
restriction sequence. `leftMixedProductHomogeneity` applies to the quotient
and to the left mixed product of the first factor's derivative with the
restricted tail. The level comparison in `RestrictedProductLevel` uses
`Mirabolic.minusExactness`, `rightMixedProductPhiMinusDetection`,
`MirabolicProductMinus.rightPhiShortExact`, and
`MirabolicProductMinus.rightPhiBoundary` to analyze the right mixed term.
The remaining case is a nonzero subrepresentation that also injects into the
quotient. The highest derivative of the tail and `leftMixedProductDerivative`
identify the cuspidal content at the level of that subrepresentation.
`cuspidalProductMirabolicSupportShift` would then force a later segment to
start at the successor of the first segment's last member. The endpoint
condition excludes this. [Zelevinsky (1980), Theorem 6.2 and §§6.3 and 6.6](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
and [Bernstein–Zelevinsky (1977), §§4.7(b) and 4.13–4.15](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)
