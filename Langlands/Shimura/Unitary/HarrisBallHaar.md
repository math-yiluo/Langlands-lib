# Haar measure in ball and compact coordinates

`ballMeasureOnSubtype r` views the invariant measure `ballMeasure r` as a
measure on the open negative-line ball. Its image under the inclusion is
`ballMeasure r` because the latter gives measure zero to the complement.
The fractional transformation formula transfers the invariance of `ballMeasure r`
to the action on the subtype.

The homeomorphism `harrisBallTrivialization I d` sends `(z, k)` to `s(z) k`,
where `s` is the ball section and `k` belongs to the compact stabilizer.
`harrisBallHaarMeasure` pushes the product of the subtype ball measure and a
measure on the stabilizer through this homeomorphism.

When the stabilizer measure is left Haar, `isHaarMeasure_harrisBallHaarMeasure`
proves that the pushforward is left Haar on the group. In the product coordinates
left multiplication by `g` acts on the ball by `z ↦ g • z` and on each compact
fiber by left multiplication by `s(g • z)⁻¹ g s(z)`. Tonelli's theorem and
invariance of the two measures give left invariance. Compact projections give
finiteness on compact sets, and open rectangles give positivity on nonempty
open sets. Haar uniqueness gives `exists_harrisBallHaar_lintegral`, the formula
for integration of a nonnegative measurable function against any left Haar
measure as a positive scalar times the iterated ball and stabilizer integral.
