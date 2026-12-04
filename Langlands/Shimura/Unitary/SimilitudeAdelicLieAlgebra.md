# The Lie algebra of the Harris similitude group at infinity

Let `D : CentralSimpleUnitaryData E K A n` be central simple algebra data
with Harris signature charts `C`, and assume that the similitude group scheme
`D.rationalGroupScheme` is smooth of relative dimension `d` over `ℚ`
(hypothesis `hsmooth`). Then the infinite adelic points `GG(𝔸_{ℚ,∞})` carry
the Library's manifold and Lie group structures
`InfiniteAdelicGroupPoints.smoothChartedSpace` and
`InfiniteAdelicGroupPoints.smoothLieGroup` (module
`Langlands.Global.InfiniteAdelicGroupManifold`), and
`D.infiniteAdelicPointsContinuousEquiv` identifies `GG(𝔸_{ℚ,∞})` with the
real points `GG(ℝ)` of the similitude group (module
`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`).

The module identifies the real Lie algebra
`𝔤 = D.realLieAlgebra = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}` (module
`Langlands.Shimura.Unitary.SimilitudeLieAlgebra`) with Mathlib's Lie algebra
`GroupLieAlgebra` of `GG(𝔸_{ℚ,∞})`: the tangent space at the identity, whose
bracket is obtained by evaluating at the identity the bracket of the associated
left-invariant vector fields. The identification is
the map `X ↦ D.adelicLieVector C hsmooth X`, the velocity at `t = 0` of the
path `t ↦ exp(tX)` (module
`Langlands.Shimura.Unitary.SimilitudeAdelicDerivative`). The comparison goes
through a linear realization of `GG(𝔸_{ℚ,∞})` in a normed algebra.

## Statements

Throughout, `𝔄` is a normed real algebra and `M : ℝ ⊗_ℚ A ≃ₐ[ℝ] 𝔄` an
isomorphism of real algebras. The Lie group structure on `GG(𝔸_{ℚ,∞})` is
the one fixed above; where Mathlib's Lie bracket on `GroupLieAlgebra` is
needed, it is taken with smoothness exponent `minSmoothness ℝ 3`, obtained
from the infinitely differentiable Lie group structure by `LieGroup.of_le`.

- `CentralSimpleUnitaryData.affinePointsEquiv_eq_pointsMap`: the affine point
  over `𝔸_{ℚ,∞}` of an infinite adelic point `x` (through
  `SchemeModel.affinePointsEquiv`) is the image of the real point
  `D.infiniteAdelicPointsContinuousEquiv x` under the isomorphism
  `ℝ ≅ 𝔸_{ℚ,∞}`.

- `CentralSimpleUnitaryData.mixedRealComponent`: the real component of the
  mixed space `ℝ^{r₁} × ℂ^{r₂}` of `ℚ` at its unique (real) infinite place, a
  continuous real linear form; `mixedRealComponent_ringEquiv_mixedSpace`: it
  recovers `t` from the image of `t ∈ ℝ` in the mixed space.

- `CentralSimpleUnitaryData.contMDiff_similitudeValues`: under `hsmooth`, each
  coordinate of the real point of `x ∈ GG(𝔸_{ℚ,∞})` in the basis
  `D.rationalBasis` (of the unit, of its inverse, the multiplier and its
  inverse, `similitudeValues`) is an infinitely differentiable real function
  on the manifold `GG(𝔸_{ℚ,∞})`.

- `CentralSimpleUnitaryData.infiniteRealizationHom D M`: the monoid
  homomorphism `x ↦ M(x_ℝ)` from `GG(𝔸_{ℚ,∞})` to `𝔄`, where `x_ℝ ∈ ℝ ⊗_ℚ A`
  is the algebra element of the real point
  `D.infiniteAdelicPointsContinuousEquiv x`
  (`infiniteRealizationHom_apply`). `contMDiff_infiniteRealizationHom`: it is
  infinitely differentiable under `hsmooth`.

- `CentralSimpleUnitaryData.realizationTangent D M hsmooth`: the derivative at
  the identity of the linear realization, the continuous linear map
  `GroupLieAlgebra → 𝔄` given by `Langlands.Geometry.Manifold.LinearAdjoint.tangent`.

- `CentralSimpleUnitaryData.realizationTangent_adelicLieVector`: for
  `X ∈ 𝔤`, `realizationTangent M (adelicLieVector X) = M X`.

- `CentralSimpleUnitaryData.injective_realizationTangent`: the derivative at
  the identity of the linear realization is injective.

- `CentralSimpleUnitaryData.symm_realizationTangent_mem`: for every
  `Z ∈ GroupLieAlgebra`, `M⁻¹(realizationTangent M Z) ∈ 𝔤`.

- `CentralSimpleUnitaryData.realizationTangent_adelicLieVector_lie`: for
  `X, Y ∈ 𝔤`,
  `realizationTangent M ⁅adelicLieVector X, adelicLieVector Y⁆ = M ⁅X, Y⁆`.

- `CentralSimpleUnitaryData.adelicLieEquivOfRealization C M hsmooth`: the
  isomorphism of real Lie algebras `𝔤 ≃ GroupLieAlgebra` whose forward map is
  `X ↦ adelicLieVector X` and whose inverse is
  `Z ↦ M⁻¹(realizationTangent M Z)`.

- `CentralSimpleUnitaryData.regularRealization`: the left regular
  representation of `ℝ ⊗_ℚ A` on its coordinates in the basis
  `1 ⊗ D.rationalBasis`, as an algebra homomorphism into the continuous linear
  endomorphisms of `ℝ^{dim A}`; `injective_regularRealization`: it is
  injective; `regularRealizationEquiv`: the resulting isomorphism of
  `ℝ ⊗_ℚ A` onto its range, a normed real algebra.

- `CentralSimpleUnitaryData.adelicLieEquiv C hsmooth`: **the Lie algebra of
  `GG(𝔸_{ℚ,∞})` is `𝔤`**, the isomorphism of real Lie algebras
  `D.realLieAlgebra ≃ GroupLieAlgebra` obtained from
  `adelicLieEquivOfRealization` with the regular realization.
  `adelicLieEquiv_apply`: its forward map is `X ↦ adelicLieVector X`.

- `CentralSimpleUnitaryData.realizationTangent_adelicLieEquiv` and
  `adelicLieEquiv_symm_apply`: for every normed real algebra `𝔄` and every
  `M : ℝ ⊗_ℚ A ≃ₐ[ℝ] 𝔄`, `realizationTangent M (adelicLieEquiv X) = M X`, and
  the inverse of `adelicLieEquiv` sends `Z` to `M⁻¹(realizationTangent M Z)`.
  So the isomorphism does not depend on the realization used to build it.

## Proof

The arguments are direct and do not follow a specific source; they are the
standard identification of the Lie algebra of a linear algebraic group with
its tangent space at the identity inside the ambient algebra, carried out
for the Library's manifold structure on `GG(𝔸_{ℚ,∞})`.

`affinePointsEquiv_eq_pointsMap` follows from
`infiniteAdelicPointsContinuousEquiv_symm_apply` and the fact that
`affinePointsEquiv` is an equivalence.

`contMDiff_similitudeValues`. By
`InfiniteAdelicGroupPoints.contMDiff_iff_coordinateSmooth` applied to the
identity map, every regular function of the group scheme, in particular each
generic coordinate `SchemeModel.variableFunction`, is a smooth map from
`GG(𝔸_{ℚ,∞})` to the mixed space of `ℚ`. Its value at `x` is the image in the
mixed space of the corresponding coordinate of `x_ℝ` (by
`affinePointEvaluation_variableFunction`, `affinePointsEquiv_eq_pointsMap` and
`similitudeValues_pointsMap`), and `mixedRealComponent` recovers that
coordinate.

`contMDiff_infiniteRealizationHom`. The realization is `M` composed with the
inverse coordinate map of the basis `1 ⊗ D.rationalBasis`, a continuous linear
map, applied to the vector of unit coordinates, which is smooth by the
previous statement.

`realizationTangent_adelicLieVector`. By the chain rule for the manifold
derivative (`mvfderiv_comp_apply_of_eq`), the image of the velocity of the
path `t ↦ exp(tX)` is the derivative at `0` of `t ↦ M(exp(tX))`. Writing
`M = P ∘ c` with `c` the coordinates in the basis `1 ⊗ D.rationalBasis` and
`P` continuous linear, the derivative at `0` of `t ↦ c(1 · exp(tX))` is
`c(X)` (`hasDerivAt_coordinates_mul_realExp` in module
`Langlands.Shimura.Unitary.SimilitudeSmoothFunctions`), so the derivative is
`P(c(X)) = M X`.

`injective_realizationTangent`. Let `Z` be a tangent vector at `1` with
`realizationTangent M Z = 0`. By the Library's separation lemma
`eq_zero_of_forall_mvfderiv_eq_zero` (module
`Langlands.Geometry.Manifold.SmoothGroupHomLie`, using bump functions), it
suffices to show that every smooth `f : GG(𝔸_{ℚ,∞}) → ℂ` has derivative `0`
along `Z` at `1`. Transport `f` to `GG(ℝ)`; it is plot-smooth
(`InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff`), hence smooth in
linear coordinates of `ℝ ⊗_ℚ A`
(`CentralSimpleUnitaryData.isSmoothReal_of_isPlotSmooth`, module
`Langlands.Shimura.Unitary.SimilitudePlotSmooth`). So near the identity
`f(x) = F(L(r(x)))` with `r` the realization, `L = c ∘ M⁻¹` continuous linear
and `F` smooth on an open set. The chain rule then gives
`d f(Z) = dF(L(d r(Z))) = dF(L 0) = 0`.

`symm_realizationTangent_mem`. Write `*` for the involution of `ℝ ⊗_ℚ A`,
`τ = M ∘ * ∘ M⁻¹` for the involution of `𝔄` transported by `M`, so that
`τ(M y) = M(y*)`, and `ν` for the multiplier, a smooth function by
`contMDiff_similitudeValues`. Every point satisfies `x_ℝ x_ℝ* = ν(x) · 1` in
`ℝ ⊗_ℚ A`; applying `M` gives `r(x) τ(r(x)) = ν(x) · 1` in `𝔄` on
`GG(𝔸_{ℚ,∞})`. Differentiating both sides at the identity with the product
rule (`HasMFDerivAt.mul'`) and `r(1) = 1`, `τ(1) = 1` gives
`τ(T) + T = dν(Z) · 1` in `𝔄` for `T = realizationTangent M Z`. Applying
`M⁻¹`, `W = M⁻¹(T)` satisfies `W + W* = dν(Z) · 1` in `ℝ ⊗_ℚ A`, that is
`W ∈ 𝔤` (`mem_similitudeLieAlgebra_iff`).

`realizationTangent_adelicLieVector_lie`. For a smooth monoid homomorphism
into a normed algebra, the Library's `LinearAdjoint.tangent_lie` (module
`Langlands.Geometry.Manifold.LinearAdjointDifferential`) states that the
derivative at the identity sends Mathlib's bracket on `GroupLieAlgebra` to the
commutator. With `realizationTangent_adelicLieVector`, the image of the
bracket is `M X · M Y − M Y · M X = M(XY − YX) = M ⁅X, Y⁆`, since the bracket
of `𝔤` is the commutator in `ℝ ⊗_ℚ A`.

`adelicLieEquivOfRealization`. Additivity, homogeneity and compatibility
with brackets of `X ↦ adelicLieVector X` are checked after applying the
injective map `realizationTangent M`, where they become those of `M` and
`realizationTangent_adelicLieVector_lie`. The inverse is well defined by
`symm_realizationTangent_mem`; it is a left inverse by
`realizationTangent_adelicLieVector`, and a right inverse after applying the
injective `realizationTangent M`.

`regularRealization` is injective because left multiplication matrices
determine the element (`Algebra.leftMulMatrix_injective`), and matrices
determine their linear maps. The statements on `adelicLieEquiv` for an
arbitrary realization `M` follow from `realizationTangent_adelicLieVector`
for `M` (the forward map is `adelicLieVector` in every case) and from
`LieEquiv.apply_symm_apply`.
