# The archimedean open-cell Haar measure and its local factors

The module proves `exists_integral_components` in the namespace
`Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet`. The archimedean open-cell Haar
measure `archimedeanOpenCellHaar F r t` on \(M_{(t+1)\times(r+1)}(F_\infty)\) is compared with
the local Haar measures `LocalJacquet.openCellHaar ℝ r t` and `LocalJacquet.openCellHaar ℂ r t`
of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md).
Some \(\kappa>0\) has the following property. Let \(g_v\) and \(g_w\) be integrable functions
on the local matrix spaces at the real places \(v\) and the complex places \(w\). Then
\(X\mapsto\prod_v g_v(X_v)\prod_w g_w(X_w)\) is integrable for `archimedeanOpenCellHaar F r t`,
and
\[
\int \prod_v g_v(X_v)\prod_w g_w(X_w)\,dX=\kappa\prod_v\int g_v\prod_w\int g_w .
\]
Here \(X_v\) is `realMatrixComponent v X`, \(X_w\) is `complexMatrixComponent w X`, and all
spaces carry their Borel σ-algebras.

## Proof

- `matrixComponentsAddEquiv r t` is the additive equivalence of
  \(M_{(t+1)\times(r+1)}(F_\infty)\) with the product
  \(\prod_v M_{(t+1)\times(r+1)}(\mathbb R)\times\prod_w M_{(t+1)\times(r+1)}(\mathbb C)\),
  \(X\mapsto((X_v)_v,(X_w)_w)\). Its inverse is entrywise
  `(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm`. Both directions are continuous
  (`continuous_matrixComponentsAddEquiv`, `continuous_matrixComponentsAddEquiv_symm`), using
  the continuity of the mixed-space coordinates (`continuous_realPlaceHom`,
  `continuous_complexPlaceHom`).
- The local measures are additive Haar measures (`isAddHaarMeasure_openCellHaar_real`,
  `isAddHaarMeasure_openCellHaar_complex`), hence σ-finite on these σ-compact spaces.
  `integrable_pi_real`, `integrable_pi_complex`, `integral_pi_real` and `integral_pi_complex`
  apply `MeasureTheory.Integrable.fintype_prod` and
  `MeasureTheory.integral_fintype_prod_eq_prod` to products over a finite index type.
- In `exists_integral_components`, let \(\varphi\) be the measurable equivalence given by the
  homeomorphism `matrixComponentsAddEquiv r t`, and let \(\rho\) be the product of the two
  finite product measures. The image of `archimedeanOpenCellHaar F r t` under \(\varphi\) is an
  additive Haar measure (`AddEquiv.isAddHaarMeasure_map`), and so is \(\rho\)
  (`Measure.pi.isAddHaarMeasure`, `Measure.prod.instIsAddHaarMeasure`). By uniqueness of Haar
  measure on this second countable locally compact group
  (`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`), the image is \(c\,\rho\) for some
  \(c\ge0\), and \(c\neq0\) because a Haar measure is positive on the whole space. Take
  \(\kappa=c\).
- For integrable local functions, the function
  \(H(p)=\prod_v g_v(p_v)\cdot\prod_w g_w(p_w)\) is integrable for \(\rho\), by
  `MeasureTheory.Integrable.mul_prod` applied to the two finite products. Hence it is
  integrable for \(c\,\rho\). The global integrand is \(H\circ\varphi\), so
  `MeasureTheory.integrable_map_equiv` gives its integrability. For the integral,
  `MeasureTheory.integral_map_equiv` and `MeasureTheory.integral_smul_nnreal_measure` give
  \(\int H\circ\varphi=c\int H\,d\rho\). Then `MeasureTheory.integral_prod_mul` and the two
  finite Fubini identities give the product of the local integrals.

The module contains definitions and theorems and states no new proposition.
