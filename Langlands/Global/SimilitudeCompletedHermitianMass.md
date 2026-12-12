# Completed Hermitian order masses

Let \(q\) be the size of the residue field at a rational finite place.
Suppose a completed Hermitian chart identifies the level-one order
subgroup and its principal congruence subgroups with the corresponding
subgroups of the smooth Hermitian integral model.
If the level of exponent \(i+1\) has Haar mass \(q^{-d(i+1)}\) for all
sufficiently large \(i\), then `measure_completedHermitianOrderLevel_one`
gives the level-one mass as
\[
\frac{\#\operatorname{SU}(\overline H)}{q^d}.
\]
Here \(\operatorname{SU}(\overline H)\) is the group of determinant-one
isometries of the reduced form over the residue coefficient tensor.

The completed order comparison identifies the two subgroup images.
The equivalence `completedHermitianResidueEquiv` uses
`RingModel.baseChangeMatrixEquiv` to identify the special-fibre point
group with this matrix group. The residue coefficient
tensor is finite because it is a finite module over a finite field.
Openness of the completed order levels gives measurability.
The congruence index calculation in `SimilitudeModelCongruenceRank`
recovers the Lie rank from successive deep masses and uses the special-fibre
point count to obtain the level-one mass.
