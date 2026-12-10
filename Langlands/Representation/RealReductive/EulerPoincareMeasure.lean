import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Representation

/-!
# The Euler–Poincaré and Lefschetz densities on `K`

For a finite-dimensional representation `F` of `G` with an operator `θ_F` and a linear map `L`
of `𝔤_ℂ`, the function `k ↦ tr(θ_F F(k)) det(1 − Ad(k⁻¹) L | 𝔭_ℂ)` on `K`. Here `L` is the map
applied to the Lie algebra arguments of cochains in `HasTwistedEulerPoincare`: for the transport
by an automorphism `θ` of `G` preserving `K` it is the complexified differential of `θ⁻¹`, which
is `dθ` when `θ` is an involution. When `θ_F F(k) = F(θ k) θ_F` and `L` preserves `𝔨_ℂ` and
`𝔭_ℂ`, the value at `k` is the alternating sum over `q` of the traces of `k ⋊ θ` on
`Λ^q 𝔭_ℂ^* ⊗ F`, and the measure with this density computes twisted Euler–Poincaré numbers
(Labesse 1991, proof of Proposition 12).
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The inclusion `𝔭_ℂ = ℂ ⊗_ℝ 𝔭 → 𝔤_ℂ`, the complexification of the inclusion of `R.pSpace`. -/
def complexPInclusion : ℂ ⊗[ℝ] R.pSpace →ₗ[ℂ] R.complexLieAlgebra :=
  R.pSpace.subtype.baseChange ℂ

/-- The projection `𝔤_ℂ → 𝔭_ℂ` along `𝔨_ℂ`, the complexification of the projection of
`𝔤 = 𝔨 ⊕ 𝔭` onto `𝔭` (`isCompl_realKAlgebra_pSpace`). -/
def complexPProjection : R.complexLieAlgebra →ₗ[ℂ] ℂ ⊗[ℝ] R.pSpace :=
  (Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
    R.isCompl_realKAlgebra_pSpace.symm).baseChange ℂ

/-- **The Lefschetz density** of `(F, θ_F)` for the linear map `L` of `𝔤_ℂ`:
`g ↦ tr(θ_F F(g)) · det(1 − P ∘ Ad(g⁻¹) ∘ L | 𝔭_ℂ)`, `P` the projection of `𝔤_ℂ` onto `𝔭_ℂ`
along `𝔨_ℂ` (the complex determinant on `ℂ ⊗_ℝ 𝔭`). For `k ∈ K` and `L` preserving `𝔨_ℂ` and
`𝔭_ℂ` (for instance the complexified differential of an automorphism preserving `𝔨` and `𝔭`),
`P ∘ Ad(k⁻¹) ∘ L` is the restriction of `Ad(k⁻¹) L` to `𝔭_ℂ`. Only the values on `K` are
used. -/
def lefschetzDensity (F : HilbertRepresentation.{v, w} G) (θF : F.Space →L[ℂ] F.Space)
    (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) (g : G) : ℂ :=
  LinearMap.trace ℂ F.Space (θF ∘L F.action g).toLinearMap *
    LinearMap.det (1 - R.complexPProjection ∘ₗ (R.complexAdjoint g⁻¹).toLinearEquiv.toLinearMap ∘ₗ
      L ∘ₗ R.complexPInclusion)

/-- **The Euler–Poincaré density** of `F`: `g ↦ tr F(g) · det(1 − P ∘ Ad(g⁻¹) | 𝔭_ℂ)`, the
Lefschetz density for `θ_F = 1` and `L = 1`; for `k ∈ K` it is `tr F(k) · det(1 − Ad(k⁻¹) | 𝔭_ℂ)`. -/
abbrev eulerPoincareDensity (F : HilbertRepresentation.{v, w} G) (g : G) : ℂ :=
  R.lefschetzDensity F (ContinuousLinearMap.id ℂ F.Space) LinearMap.id g

end Langlands.RealReductive.RealReductiveGroup
