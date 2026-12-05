# The invariant measure on the negative-line ball

Let \(B=\{z\in\mathbb C^r:|z|^2<1\}\) be the Library's ball
`harrisNegativeBallSet r`, with \(|z|^2=\sum_i|z_i|^2\) (`harrisBallNormSq`), and
let \(J\) be the signature matrix `signatureMatrix (r+1) r`. This file proves
that the measure
\[
  dV_{\mathrm{inv}}(z)=(1-|z|^2)^{-(r+1)}\,dV(z)\quad\text{on }B
\]
is preserved by the fractional map \(z\mapsto a\cdot z\)
(`harrisBallCoordinates`) of every matrix \(a\) with \(a^*Ja=J\). Here
\(dV\) is Lebesgue measure (`volume`) on \(\mathbb C^r\). The notation
\(j(a,z)\), \(J(a,z)\) for the automorphy factors is that of the module
`HarrisBallCocycle`.

## Matrices preserving the form

Assume \(a^*Ja=J\).

- `det_ne_zero_of_preserves`: \(\det a\ne0\), since
  \(|\det a|^2=1\) (`normSq_det_eq_one`).
- `inv_preserves`: \(a^{-1}\) also preserves the form, because
  \((a^{-1})^*Ja^{-1}=(a^{-1})^*(a^*Ja)a^{-1}=J\).
- `harrisBallCoordinates_mem`: \(a\) maps \(B\) into \(B\), by
  \(1-|a\cdot z|^2=(1-|z|^2)/|j(a,z)|^2\) and \(j(a,z)\ne0\) on \(B\).
- `harrisBallCoordinates_inv_harrisBallCoordinates`:
  \(a^{-1}\cdot(a\cdot z)=z\) for \(z\in B\). This uses the Library's
  composition law `harrisBallCoordinates_mul`, which needs
  \(j(a,z)\ne0\).
- `injOn_harrisBallCoordinates` and `image_harrisBallCoordinates`: the map
  \(z\mapsto a\cdot z\) is injective on \(B\) and its image is exactly
  \(B\). Surjectivity applies the previous item to \(a^{-1}\).

## The real Jacobian

`hasFDerivAt_harrisBallCoordinates_real` restricts the complex derivative
\(j(a,z)^{-1}J(a,z)\) of `hasFDerivAt_harrisBallCoordinates` to a real-linear
map. `det_restrictScalars_ballDerivative` computes its real determinant, for
\(a^*Ja=J\) and \(j(a,z)\ne0\):
\[
  \det\nolimits_{\mathbb R}\bigl(j(a,z)^{-1}J(a,z)\bigr)=|j(a,z)|^{-2(r+1)}.
\]
The real determinant of a complex-linear map is the norm from \(\mathbb C\)
to \(\mathbb R\), that is \(|\cdot|^2\), of its complex determinant
(Mathlib's `LinearMap.det_restrictScalars` and `Algebra.norm_complex_apply`).
The complex determinant is \(j^{-r}\det J(a,z)\), and
\(\det J(a,z)=\det a/j(a,z)\) by `det_ballFactor_mul_ballDenom`, with
\(|\det a|=1\).

## The measure

`ballDensity z` is \((1-|z|^2)^{-(r+1)}\), as a real number.
`ballMeasure r` is Lebesgue measure restricted to \(B\), with density
`ENNReal.ofReal (ballDensity z)`. It vanishes off \(B\)
(`ballMeasure_compl`). `ballMeasure_apply` and `lintegral_ballMeasure` write
measures and lower integrals as integrals over \(B\) against the density.
It is σ-finite (an instance). On \(B\) the density is at least one
(`one_le_ballDensity`) and continuous (`continuousOn_ballDensity`). Hence:

- `volume_le_ballMeasure`: \(V(s)\le V_{\mathrm{inv}}(s)\) for measurable
  \(s\subseteq B\);
- `ballMeasure_pos_of_isOpen`: nonempty open subsets of \(B\) have positive
  measure;
- `ballMeasure_lt_top_of_isCompact`: compact subsets of \(B\) have finite
  measure, since the density is bounded on them.

The density transforms by the inverse of the Jacobian
(`ballDensity_harrisBallCoordinates`). For \(z\in B\), with
\(N=|j(a,z)|^2\),
\[
  N^{-(r+1)}\cdot\Bigl(\frac{1-|z|^2}{N}\Bigr)^{-(r+1)}=(1-|z|^2)^{-(r+1)}.
\]

`measurePreserving_harrisBallCoordinates` is the main result: for
\(a^*Ja=J\), the map \(z\mapsto a\cdot z\) is measurable
(`measurable_harrisBallCoordinates`) and preserves `ballMeasure r`. For a
measurable set \(t\), the proof applies Mathlib's change of variables formula
`lintegral_image_eq_lintegral_abs_det_fderiv_mul` on \(B\) to the indicator
of \(t\) times the density. It then uses that the image of \(B\) is \(B\),
and compares the integrands pointwise on \(B\) by the transformation rule of
the density.

## Provenance

The invariant measure \((1-|z|^2)^{-(r+1)}dV\) on the complex unit ball is
classical: it is the volume form of the Bergman metric of the ball, which is
invariant under the biholomorphic automorphisms. The computation here is
derived directly in the Library's matrix model from the facts of
`HarrisBallCocycle`.
