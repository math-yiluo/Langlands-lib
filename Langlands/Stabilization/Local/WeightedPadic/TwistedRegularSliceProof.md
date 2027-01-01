# Twisted descent at the semisimple part

`Langlands.Stabilization.Local.WeightedPadic.twistedRegularSlice` proves `TwistedRegularSliceStatement`. It applies `SliceTopology.slice_of_inputs` to `fixedSlice`, `smallInvariantChart`, `invariantChart` and `Distribution.principalCharacter`.

Write the point as \(us\) by rational Jordan decomposition. Represent the centralizer of \(s\) by a smooth affine fixed subgroup and take its neutral component \(J\). Twisted centralizer reductivity makes \(J\) connected reductive. The rational image of \(J\) has finite index in the full rational centralizer \(C\) by the rational component quotient, and contains every unipotent of \(C\). Restrict the source character to \(J(F)\). The proof works without using singularity or the additional character condition on the stabilizer of \(us\).

The closed embedding \(J(F)\to C\) is open by finite index. Right invariance of Haar on \(J(F)\) therefore gives right invariance on \(C\) by `right_invariant`. `good_piece` supplies the chart piece with open projection, closed saturation and transporter control. Apply `principal` with the translated action, restoring the ambient coordinate by right multiplication by \(s\). This constructs a single `Passage`. Its `comparison` and `factor` give the two required properties after extending its test by zero to the full Lie algebra and restricting to the derived algebra.

## Regular comparison

The forward distribution correspondence on the chart gives a normalized twisted orbital row up to a scalar whenever the corresponding twisted point is regular. Such points occur densely by openness of the projection. Outside the invariant chart the extended test vanishes on the entire orbit. For a prescribed regular form, `dense_comparison` moves its orbit representative within a Cartan, where the stabilizer stays fixed. Compact control of conjugators and local constancy preserve the evaluations of any prescribed finite family of tests under this transport. The resulting regular twisted point and proportionality scalar work simultaneously for that family.

## Factorization on the given orbit

Apply the reverse correspondence to a covariant distribution supported on the orbit of \(us\). All full-centralizer translates of the unipotent \(u\) have chart logarithms in the derived Lie algebra and in the null cone by `smallInvariantChart`. Thus the distribution on the chart piece, pushed to the full Lie algebra, factors through closed restriction to the derived algebra. Surjectivity of restriction gives cone support and covariance for the resulting form. This uses the same linear map on tests as regular comparison.
