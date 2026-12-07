# The Cayley chart of the Harris norm-one group

The module `Langlands.Shimura.HarrisUnitaryCayleyChart` (file
`Langlands/Shimura/Unitary/HarrisUnitaryCayleyChart.lean`) builds a chart of the Harris
norm-one group \(G=\)`HarrisUnitaryGroup n I d` around the identity. The chart is the classical
Cayley transform. Its point is that, unlike the exponential chart, it turns left-invariant
vector fields into **polynomial** vector fields, which are analytic with explicit formulas.

## Cayley transform in an algebra

For a real algebra \(R\) (section `Cayley`), with `Ring.inverse` as the inverse:

- `cayleyTransform Y = (1 + Y) (1 - Y)⁻¹` and `cayleyInverse g = 1 - 2 (g + 1)⁻¹`.
- `cayleyTransform_add_one`: if \(1-Y\) is a unit, then \(C(Y)+1=2(1-Y)^{-1}\) is a unit, with
  inverse \(\tfrac12(1-Y)\).
- `cayleyInverse_cayleyTransform` and `cayleyTransform_cayleyInverse` say the two maps are
  mutually inverse where \(1-Y\), respectively \(g+1\), is a unit. `isUnit_one_sub_cayleyInverse`
  gives the unit condition of the inverse.
- For an algebra involution \(\sigma\) (`AlgebraInvolution ℝ R`):
  `cayleyTransform_mul_involution` says \(\sigma Y=-Y\) implies \(C(Y)\,\sigma(C(Y))=1\).
  `involution_cayleyInverse` says that \(g\sigma(g)=\sigma(g)g=1\) implies
  \(\sigma(C^{-1}(g))=-C^{-1}(g)\).
- In a complete normed algebra (section `CayleyAnalytic`), `analyticAt_cayleyTransform` and
  `analyticAt_cayleyInverse` give analyticity. `hasDerivAt_cayleyInverse_mul_exp` computes the
  key derivative: the derivative at \(t=0\) of \(t\mapsto C^{-1}(C(Y)\exp(tX))\) is
  \(\tfrac12(1+Y)X(1-Y)\).

## The chart of the norm-one group

Write \(\mathfrak s=\)`HarrisUnitaryLieModel n I d` for the real Lie model, the skew elements
\(\sigma Y=-Y\) of \(M=\prod_{i\in I}M_n(\mathbb C)\) (`mem_harrisUnitaryLieModel_iff`). Write
\(F_c\) for the Euclidean space of dimension \(\dim_{\mathbb R}\mathfrak s\), and
`harrisLieCoord n I d : S ≃L[ℝ] Fc` for the coordinate isomorphism `toEuclidean`.

- `harrisCayleyParam n I d x` is the point of \(\mathfrak s\) with coordinates \(x\), viewed in
  \(M\). The chart domain `harrisCayleyDomain n I d` consists of the \(x\) with \(1-Y\) a unit.
  It is open (`isOpen_harrisCayleyDomain`) and contains \(0\) (`zero_mem_harrisCayleyDomain`).
- `harrisCayleyPoint n I d x` is the group element \(C(Y)\) on the domain (and \(1\)
  elsewhere). Its matrix is \(C(Y)\) (`harrisUnitaryMatrix_harrisCayleyPoint`), and
  `harrisCayleyPoint_zero` gives the identity at \(0\).
- `harrisCayleyCoord n I d g` is the coordinate vector of \(C^{-1}(g)\).
  `harrisCayleyPoint_coord` and `harrisCayleyCoord_point` say point and coordinates are
  inverse where \(g+1\), respectively \(1-Y\), is a unit. `eventually_harrisCayleyPoint_coord`
  gives the same near a parameter of a continuous curve.
- `contDiffOn_comp_harrisCayleyPoint`: a function \(f\) on \(G\) with
  \(Y\mapsto f(\exp(Y)g)\) smooth at \(0\) for every \(g\) is smooth in the Cayley chart.
- `harrisCayleyFrameMap n I d x` and `harrisCayleyFrame n I d X x` give the vector field
  \(x\mapsto\) coordinates of \(\tfrac12(1+Y)X(1-Y)\), projected to \(\mathfrak s\).
  `harrisCayleyFrame_apply` unfolds it. By `analyticOnNhd_harrisCayleyFrame` it is analytic on
  all of \(F_c\), being polynomial in \(x\).
- `harrisCayleyFrame_span`: on the domain the frame fields of a spanning family of
  \(\mathfrak s\) span. The frame map is onto: \(1\pm Y\) are units (\(1+Y=\sigma(1-Y)\)), and
  for skew \(Z\) the element \(X=2(1+Y)^{-1}Z(1-Y)^{-1}\) is skew with
  \(\tfrac12(1+Y)X(1-Y)=Z\). A covector killing every frame field of the spanning family
  therefore kills the image of the frame map, which is everything.
- `fderiv_comp_harrisCayleyPoint_frame`: if \(f\) is differentiable in the chart at \(x\), and
  \(t\mapsto f(g\exp(tX))\) has derivative \(L\) at \(0\) for the Cayley point \(g\) of \(x\),
  then the chart derivative of \(f\) at \(x\) along the frame field of \(X\) is \(L\). The proof
  differentiates \(t\mapsto C^{-1}(g\exp(tX))\) by `hasDerivAt_cayleyInverse_mul_exp` and
  applies the chain rule.
- `analyticAt_harrisCayleyCoord_exp`: the coordinates of a one-parameter subgroup
  \(t\mapsto\exp(tY_0)\) are analytic at \(0\), vanish at \(0\), and near \(0\) lie in the domain,
  where their Cayley points recover \(\exp(tY_0)\).
