import Langlands.Representation.Archimedean.HermitianGrading
import Langlands.Representation.RealReductive.Pair
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The index density of a Hermitian grading

Let `R` be a linear real reductive group with maximal compact subgroup `K`, and let
`Hg` be a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of its Harish-Chandra pair
`R.harishChandraPair`. For a finite-dimensional representation `σ_K` of `K` on `E`, the
*index density* is the function on `K`
`φ_E(k) = ∑_i (−1)^i tr(Λ^i Ad(k⁻¹)|_{𝔭⁻} ⊗ σ_K(k⁻¹))`,
extended by `0` off `K`. It is the alternating sum of the characters of the
representations `Λ^i 𝔭⁻ ⊗ E` of `K`, evaluated at `k⁻¹`. When `σ_K` is continuous, these
values are the complex conjugates of the characters at `k` (averaging over the compact group
`K` makes the action unitary), and `φ_E` is the Dolbeault form of the conjugate of the
density `ϕ_{P,γ}` of Labesse 1991, §2, p. 609: for the chamber `P_n` of the roots in `𝔭⁺`,
the half-spin labels fixed by Labesse's printed character product on the spin cover, and
the genuine coefficient `γ = E ⊗ e^{−ρ_n}`, with no sign. With the even and odd labels of
`Λ 𝔭⁺` instead, the index carries the factor `(−1)^{dim 𝔭⁻}` (see the Markdown). The module
also defines the predicate
`IsKTypeDifferential`:
a Lie algebra map `σ : 𝔨_ℂ → End E` is the differential of `σ_K`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G) {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- **`σ` is the differential of `σ_K`.** For a representation `σ_K` of `K = R.maximalCompact`
on `E` and a Lie algebra map `σ : 𝔨_ℂ → End E` (`𝔨_ℂ = R.harishChandraPair.kAlgebra`):
every matrix coefficient `k ↦ ℓ(σ_K(k) e)` is continuous, and along every curve `γ` in `K`
with tangent vector `X ∈ 𝔨_ℂ` (`R.IsPairTangent γ X`) the function `t ↦ ℓ(σ_K(γ(t)) e)` has
derivative `ℓ(σ(X) e)` at `0`. These are the conditions of `HarishChandraPair.IsGKModule`
that concern `K` and `𝔨` only. -/
def IsKTypeDifferential (σK : Representation ℂ R.maximalCompact E)
    (σ : R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) : Prop :=
  (∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k : R.maximalCompact => ℓ (σK k e)) ∧
  ∀ (γ : ℝ → R.maximalCompact) (X : R.harishChandraPair.kAlgebra),
    R.IsPairTangent γ (X : R.complexLieAlgebra) → ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (σK (γ t) e)) (ℓ (σ X e)) 0

open Classical in
/-- **The index density** `φ_E : G → ℂ` of a Hermitian grading `Hg` and a representation
`σ_K` of `K` on `E`: at `k ∈ K`,
`φ_E(k) = ∑_{i ≤ dim 𝔭⁻} (−1)^i tr(Λ^i Ad(k⁻¹)|_{𝔭⁻} ⊗ σ_K(k⁻¹))`,
where `Ad(k⁻¹)|_{𝔭⁻}` is `Hg.minusAd k⁻¹`; off `K`, `φ_E = 0`. -/
def indexDensity (Hg : HermitianGrading R.harishChandraPair)
    (σK : Representation ℂ R.maximalCompact E) : G → ℂ := fun g =>
  if h : g ∈ R.maximalCompact then
    ∑ i ∈ Finset.range (Module.finrank ℂ Hg.minus + 1),
      (-1 : ℂ) ^ i * LinearMap.trace ℂ (⋀[ℂ]^i Hg.minus ⊗[ℂ] E)
        (TensorProduct.map (exteriorPower.map i (Hg.minusAd (⟨g, h⟩ : R.maximalCompact)⁻¹))
          (σK (⟨g, h⟩ : R.maximalCompact)⁻¹))
  else 0

end RealReductiveGroup

end Langlands.RealReductive
