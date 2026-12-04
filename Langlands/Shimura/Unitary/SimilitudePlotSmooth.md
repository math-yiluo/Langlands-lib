# Plot-smooth functions on real similitude points are smooth

This module compares two notions of smoothness for complex functions on the
real points of a similitude group.

- On the group-scheme side, `GroupScheme.IsPlotSmooth` (module
  `Langlands.GroupScheme.AffinePointSmoothFunctions`) calls a function on the
  affine points of a group scheme over a coefficient algebra plot-smooth when
  it is smooth along every *coordinate-smooth* family: for every real normed
  space `E`, every manifold `M` modelled on `E` and every map `p` from `M` to
  the affine points such that, for each regular function `a` of the group
  scheme, `x ↦ c(a(p(x)))` is smooth (with `c` a fixed ring map from the
  coefficient algebra to a normed real algebra), the composite `f ∘ p` is
  smooth.
- On the similitude side, `AlgebraInvolution.IsSmoothReal` (module
  `Langlands.Shimura.Unitary.SimilitudeSmoothFunctions`) calls a function on
  `σ.Points ℝ` smooth when, in every system of real linear coordinates
  `ℝ ⊗_ℚ A ≃ ℝ^d`, it is locally the restriction of a smooth function on an
  open subset of `ℝ^d`.

The module proves that the first implies the second. The converse is not
proved here.

Throughout, `A` is a `ℚ`-algebra, `σ` an involution of `A`, `b` a basis of
`A` indexed by a finite type `κ`, and `SchemeModel.groupScheme b σ` the
similitude group scheme over `ℚ` built from `b`
(`Langlands.Shimura.Unitary.RationalGroupScheme`). The coefficient algebra on
the group-scheme side is the ring of rational infinite adeles `𝔸_{ℚ,∞}`, with
the ring isomorphism `InfiniteAdeleRing.ringEquiv_mixedSpace ℚ` onto the
mixed space `ℝ^{r₁} × ℂ^{r₂}` of `ℚ` as the coefficient map `c`. This is the
coefficient map used for infinite slices in
`Langlands.Automorphic.GroupSchemePlotSmooth`.

## Statements

- `modelPoint e x hx c hc hxc`: for an algebra isomorphism
  `e : ℝ ⊗_ℚ A ≃ₐ[ℝ] 𝔄`, a unit `x` of `𝔄` and a real number `c ≠ 0` with
  `x · e(σ_ℝ(e⁻¹ x)) = c · 1` (where `σ_ℝ` is the base change of `σ`), the
  real similitude with algebra coordinate `e⁻¹ x` and multiplier `c`.
  `modelPoint_realElement` records its algebra coordinate, and
  `modelPoint_eq` that a real point with algebra coordinate `e⁻¹ x` and
  multiplier `c` is this model point.

- `similitudeValues_pointsMap`: for an algebra map `φ : S → T` of
  commutative `ℚ`-algebras and a point `g` over `S`, the coordinates of
  `σ.pointsMap φ g` in the basis `b` (of the unit, of its inverse, the
  multiplier and its inverse) are the images under `φ` of those of `g`.

- `infiniteRealPoint b x`: the real similitude attached to an affine point
  `x` of `SchemeModel.groupScheme b σ` over `𝔸_{ℚ,∞}`, through
  `SchemeModel.affinePointsEquiv` and the isomorphism
  `RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv : ℝ ≅ 𝔸_{ℚ,∞}`.
  `infiniteRealPoint_symm` states that the inverse construction recovers a
  real point.

- `isSmoothReal_of_isPlotSmooth_of_model`: assume `A` is finite-dimensional
  over `ℚ` and nontrivial, and let `e : ℝ ⊗_ℚ A ≃ₐ[ℝ] 𝔄` be an isomorphism
  with a complete normed real algebra. If `f : σ.Points ℝ → ℂ` is such that
  `x ↦ f(infiniteRealPoint b x)` is plot-smooth on the affine points of
  `SchemeModel.groupScheme b σ` over `𝔸_{ℚ,∞}` (coefficient map
  `InfiniteAdeleRing.ringEquiv_mixedSpace ℚ`), then `σ.IsSmoothReal f`.

- `isSmoothReal_of_isPlotSmooth`: the same conclusion under the same
  hypotheses on `A` and `f`, without a given normed model.

- `CentralSimpleUnitaryData.isSmoothReal_of_isPlotSmooth`: for central
  simple algebra data `D : CentralSimpleUnitaryData E K A n`
  (`Langlands.Shimura.Unitary.CMData`; `D.rationalInvolution` is its
  involution regarded over `ℚ`), a function `f` on the real points of the
  similitude group whose pullback `x ↦ f(D.infiniteAdelicPointsContinuousEquiv x)` to
  the points of `D.rationalGroupScheme` over `𝔸_{ℚ,∞}` is plot-smooth
  satisfies `D.rationalInvolution.IsSmoothReal f`. The equivalence
  `D.infiniteAdelicPointsContinuousEquiv` is in
  `Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`.

## Proof

The argument is a direct one in differential calculus and does not follow a
specific source.

`isSmoothReal_of_isPlotSmooth_of_model`. Since `ℝ ⊗_ℚ A` is nonzero and
finite-dimensional, so is `𝔄`, and the Hahn–Banach theorem
(`exists_dual_vector''`) gives a continuous linear functional `ℓ` on `𝔄`
with `ℓ(1) = 1`. Transport `σ_ℝ` to `τ = e ∘ σ_ℝ ∘ e⁻¹`, a continuous real
linear involution of `𝔄` that fixes `1` and reverses products; every real
point `g` with multiplier `ν(g)` satisfies `e(g) τ(e(g)) = ν(g) · 1`.

Fix linear coordinates `c : ℝ ⊗_ℚ A ≃ ℝ^d` and a real point `g₀`. The local
retraction `SimilitudeCalculus.exists_similitudeRetraction` (module
`Langlands.Shimura.Unitary.SimilitudeLocalRetraction`) at `x₀ = e(g₀)` gives
an open set `Ω ∋ x₀` and a map `r` such that, for `y ∈ Ω`, `r(y)` is a unit
similitude with multiplier `m(y) = ℓ(y τ(y)) ≠ 0`, `r` fixes the
similitudes in `Ω`, and `r`, `y ↦ r(y)⁻¹`, `y ↦ m(y)⁻¹` are infinitely
differentiable on `Ω`. For `y ∈ Ω` let `P(y)` be the model point of `r(y)`
with multiplier `m(y)`, and let `F(z) = f(P(Ψ z))` on the open set
`Ψ⁻¹(Ω)`, where `Ψ = e ∘ c⁻¹` (and `F = 0` elsewhere).

*Agreement.* If `e(g) ∈ Ω`, then `r(e(g)) = e(g)` and `m(e(g)) = ν(g)`
(because `ℓ(1) = 1`), so `P(e(g)) = g` by `modelPoint_eq` and
`F(c(g)) = f(g)`.

*Smoothness.* Let `z₀ ∈ Ψ⁻¹(Ω)`. Working in `W = EuclideanSpace ℝ (Fin d)`,
the open set `Ψ⁻¹(Ω)` contains a ball `B` around `z₀`, and
`OpenPartialHomeomorph.univBall` is an infinitely differentiable map
`u : W → B` with infinitely differentiable inverse on `B`
(`contDiff_univBall`, `contDiffOn_univBall_symm`). Put `y = Ψ ∘ u` (in the
coordinates of `W`) and let `p(w)` be the affine point over `𝔸_{ℚ,∞}`
corresponding to the real point `P(y(w))`. Each regular function `a` of the
group scheme is the class of a polynomial `P₀` in the generic coordinates;
by `SchemeModel.affinePointEvaluation_symm`, `similitudeHom_quotient` and
`similitudeValues_pointsMap`, its value along `p`, sent to the mixed space,
is `ψ(P₀(v(w)))`, where `v(w)` are the coordinates of `r(y(w))` and of its
inverse and the numbers `m(y(w))`, `m(y(w))⁻¹`, and `ψ : ℝ → ℝ^{r₁} × ℂ^{r₂}`
is the composite of `ℝ ≅ 𝔸_{ℚ,∞}` with the mixed-space isomorphism, a
continuous additive map and hence real linear. These coordinates are
infinitely differentiable in `w`, so `p` is coordinate-smooth, and
plot-smoothness makes `w ↦ f(P(y(w))) = F(u(w))` infinitely differentiable
on `W`. Composing with the inverse of `u` on `B` shows that `F` is
infinitely differentiable near `z₀`.

`isSmoothReal_of_isPlotSmooth`. The left regular representation of
`ℝ ⊗_ℚ A` in the basis `1 ⊗ b` (`Algebra.leftMulMatrix`, then
`Matrix.toLinAlgEquiv'`) is an injective algebra map into the continuous
linear endomorphisms of `ℝ^κ` with the operator norm. Its image is a
finite-dimensional, hence closed and complete, normed subalgebra, and
`AlgEquiv.ofInjective` identifies `ℝ ⊗_ℚ A` with it; the previous theorem
applies.

`CentralSimpleUnitaryData.isSmoothReal_of_isPlotSmooth` applies
`isSmoothReal_of_isPlotSmooth` to `D.rationalInvolution` with the basis
`D.rationalBasis`; `A` is finite over `ℚ` (`D.finite_rat`) and simple, hence
nontrivial, and `D.infiniteAdelicPointsContinuousEquiv x` is by definition
`infiniteRealPoint` of `x`.
