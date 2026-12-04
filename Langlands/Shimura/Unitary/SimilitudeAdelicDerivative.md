# Right derivatives of the Harris similitude group as orbit derivatives

This module compares two ways of differentiating complex functions on the
real points of the similitude group of central simple algebra data.

- On the similitude side, for `D : CentralSimpleUnitaryData E K A n` and
  Harris signature charts `C`, the real Lie algebra `D.realLieAlgebra` (the
  `X ∈ ℝ ⊗_ℚ A` with `X + X* ∈ ℝ · 1`) acts on functions on `GG(ℝ)` by the
  right derivative `D.rightDerivative C X f g = d/dt f(g · exp(tX))` at
  `t = 0` (module `Langlands.Shimura.Unitary.SimilitudeSmoothFunctions`),
  where `exp = D.pointsExp C` is computed in the matrix model
  `D.realMatrixEquiv C` (module `Langlands.Shimura.Unitary.SimilitudeArchimedean`).
- On the group-scheme side, when `D.rationalGroupScheme` is smooth of relative
  dimension `d` over `ℚ`, the infinite adelic points `GG(𝔸_{ℚ,∞})` carry the
  manifold structure `InfiniteAdelicGroupPoints.smoothChartedSpace` and the
  Lie group structure `InfiniteAdelicGroupPoints.smoothLieGroup` (module
  `Langlands.Global.InfiniteAdelicGroupManifold`), and an element `Y` of
  Mathlib's Lie algebra `GroupLieAlgebra` of this Lie group differentiates a
  smooth function `f` along right translation by
  `Langlands.Geometry.Manifold.groupDirectionalValue`.

The two groups are identified by the topological group isomorphism
`D.infiniteAdelicPointsContinuousEquiv : GG(𝔸_{ℚ,∞}) ≃ GG(ℝ)` (module
`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`). The module attaches
to each `X ∈ D.realLieAlgebra` an element of `GroupLieAlgebra` and shows that
it differentiates in the same way as `X`.

## Statements

- `AlgebraInvolution.coordinateSmooth_of_contDiff`: let `σ` be an involution
  of a `ℚ`-algebra `A` with basis `b`, and let `y : W → σ.Points ℝ` be a
  family of real similitudes parametrized by a real normed space `W`. If the
  coordinates of `y(w)` in the basis `b` (of the unit, of its inverse, the
  multiplier and its inverse, `σ.similitudeValues b`) are infinitely
  differentiable functions of `w`, then the family of points of
  `SchemeModel.groupScheme b σ` over `𝔸_{ℚ,∞}` obtained from `y` through
  `RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv : ℝ ≅ 𝔸_{ℚ,∞}` and
  `SchemeModel.affinePointsEquiv` is coordinate-smooth
  (`GroupScheme.CoordinateSmooth`, coefficient map
  `InfiniteAdeleRing.ringEquiv_mixedSpace ℚ`).

- `CentralSimpleUnitaryData.infiniteAdelicPointsContinuousEquiv_symm_apply`:
  the inverse of `D.infiniteAdelicPointsContinuousEquiv` sends a real point
  `g` to the affine point corresponding to `g` through `ℝ ≅ 𝔸_{ℚ,∞}` and
  `SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution`.

- `CentralSimpleUnitaryData.contDiff_similitudeValues_pointsExp`: for
  `X ∈ D.realLieAlgebra`, the coordinates of `exp(tX)` in the basis
  `D.rationalBasis` are infinitely differentiable functions of `t ∈ ℝ`.

- `CentralSimpleUnitaryData.pointsExpPath C X`: the path
  `t ↦ exp(tX)` in `GG(𝔸_{ℚ,∞})`, that is, the inverse of
  `D.infiniteAdelicPointsContinuousEquiv` applied to `D.pointsExp C (t • X)`.
  `pointsExpPath_zero`: it starts at `1`.

- `CentralSimpleUnitaryData.contMDiff_pointsExpPath`: if
  `D.rationalGroupScheme` is smooth of relative dimension `d`, this path is
  infinitely differentiable for the manifold structure
  `InfiniteAdelicGroupPoints.smoothChartedSpace`.

- `CentralSimpleUnitaryData.adelicLieVector C hsmooth X`: the velocity of the
  path `t ↦ exp(tX)` at `t = 0`, as an element of `GroupLieAlgebra` of
  `GG(𝔸_{ℚ,∞})` (`Langlands.Geometry.Manifold.leftPathVelocity` at `0`, the
  derivative at `0` of `s ↦ exp(0)⁻¹ exp(sX)`).

- `CentralSimpleUnitaryData.rightDerivative_comp_symm`: assume
  `D.rationalGroupScheme` is smooth of relative dimension `d`, let
  `f : GG(𝔸_{ℚ,∞}) → ℂ` be infinitely differentiable for this manifold
  structure, `X ∈ D.realLieAlgebra` and `g ∈ GG(ℝ)`. Write `ι` for the inverse
  of `D.infiniteAdelicPointsContinuousEquiv`. Then

  `D.rightDerivative C X (f ∘ ι) g = groupDirectionalValue (adelicLieVector X) f (ι g)`.

## Proof

The arguments are direct and do not follow a specific source.

`coordinateSmooth_of_contDiff`. Each global regular function `a` of the group
scheme is the class of a polynomial `P₀` in the generic coordinates, because
the coordinate ring is a quotient of a polynomial ring
(`Ideal.Quotient.mk_surjective`). By `SchemeModel.affinePointEvaluation_symm`,
`similitudeHom_quotient` and `similitudeValues_pointsMap`, the value of `a`
at the point attached to `y(w)`, sent to the mixed space `ℝ^{r₁} × ℂ^{r₂}` of
`ℚ`, is `ψ(P₀(v(w)))`, where `v(w)` are the coordinates of `y(w)` and
`ψ : ℝ → ℝ^{r₁} × ℂ^{r₂}` is the composite of `ℝ ≅ 𝔸_{ℚ,∞}` with the
mixed-space isomorphism, a continuous additive map and hence real linear.
A polynomial in infinitely differentiable functions is infinitely
differentiable (induction on `P₀`), and so is its image under the continuous
linear map `ψ`.

`infiniteAdelicPointsContinuousEquiv_symm_apply` follows from
`AlgebraInvolution.infiniteRealPoint_symm` (module
`Langlands.Shimura.Unitary.SimilitudePlotSmooth`) and injectivity of the
equivalence.

`contDiff_similitudeValues_pointsExp`. Through the matrix model
`e = D.realMatrixEquiv C : ℝ ⊗_ℚ A ≅ ∏_τ Mₙ(ℂ)` with the operator norm, the
coordinate of `exp(tY)` along a real linear form `L` is
`L(e⁻¹(exp(t · e(Y))))`. The exponential series is analytic
(`NormedSpace.exp_analytic`), hence infinitely differentiable, and
`t ↦ t · e(Y)` and the continuous linear map `L ∘ e⁻¹` are smooth. The unit
coordinates are those of `exp(tX)` and of its inverse `exp(-tX)`, each
along a coordinate form of the basis `1 ⊗ D.rationalBasis` of `ℝ ⊗_ℚ A`. The
multiplier of `exp(tX)` is `e^{tc}` with `X + X* = c · 1`
(`lieMultiplier` is linear), and its inverse is `e^{-tc}`.

`contMDiff_pointsExpPath`. By
`InfiniteAdelicGroupPoints.contMDiff_iff_coordinateSmooth`, smoothness of a
map into `GG(𝔸_{ℚ,∞})` for the Library's manifold structure is equivalent to
coordinate-smoothness. The path is rewritten by
`infiniteAdelicPointsContinuousEquiv_symm_apply`, and
`coordinateSmooth_of_contDiff` applies with the coordinates of the previous
statement.

`rightDerivative_comp_symm`. Put `c(t) = ι(g) · pointsExpPath X t`, a smooth
path with `c(0) = ι(g)`, since left multiplication is smooth on the Lie
group. The Library's derivative along a path
(`Langlands.Geometry.Manifold.hasDerivAt_comp_path`) states that
`t ↦ f(c(t))` has derivative at `0` the orbit derivative of `f` at `c(0)` in
the direction `leftPathVelocity c 0`. Since `ι` is a group homomorphism,
`f(c(t)) = f(ι(g · exp(tX)))`, whose derivative at `0` is the right
derivative of `f ∘ ι` at `g`. Finally `c(0)⁻¹ c(s) = pointsExpPath X s`, so
the velocity of `c` at `0` is `adelicLieVector X`.
