import Langlands.Representation.RealReductive.CompactCartanFullFiniteHighestWeight
import Langlands.Representation.RealReductive.CompactCartanFullIrreducibleHighestWeight
import Langlands.Representation.RealReductive.CompactCartanIntegrate
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Finite-dimensional translation factors for a compact Cartan -/

noncomputable section
open Langlands.Archimedean
set_option autoImplicit false
universe u v w
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {μ : 𝔱 →ₗ[ℝ] ℂ}

/-- The factor used to translate by `μ` has a highest vector for the full positive system. -/
def IsCompactCartanTranslationFactor (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (μ : 𝔱 →ₗ[ℝ] ℂ)
    (F : GKModule.{u,v,w} R) : Prop :=
  FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
    R.compactCartanHighestWeightSpace Δ F.lieAction μ ≠ ⊥

/-- Every dominant analytically integral weight has a translation factor which is already
irreducible under the complex Lie algebra and cyclic on a highest vector. -/
theorem exists_compactCartanTranslationFactor [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hdom : R.IsDominant 𝔱 Δ μ) (hint : R.IsAnalyticallyIntegral 𝔱 μ) :
    ∃ F : GKModule.{u,v,max u v} R, R.IsCompactCartanTranslationFactor Δ μ F ∧
      (∃ x : F.Space, x ≠ 0 ∧ x ∈ R.compactCartanHighestWeightSpace Δ F.lieAction μ ∧
        cyclicLieSubmodule F.lieAction x = ⊤) ∧
      ∀ S : Submodule ℂ F.Space, (∀ X z, z ∈ S → F.lieAction X z ∈ S) → S = ⊥ ∨ S = ⊤ := by
  obtain ⟨M, _, _, _, d, x, hx₀, hx, hcyc⟩ :=
    R.exists_finiteDimensional_fullHighestWeightModule h𝔱 hΔ ⟨hdom, hint⟩
  obtain ⟨V, _, _, _, D, y, hy₀, hy, hgen, hirr⟩ :=
    R.exists_irreducible_fullHighestWeightModule hx₀ hx hcyc
  obtain ⟨ρ, hρ⟩ := R.exists_isGKModule_of_weight h𝔱 hint
    (R.mem_compactCartanHighestWeightSpace.mp hy).1 hgen
  let F : GKModule.{u,v,max u v} R :=
    { Space := V, compactAction := ρ, lieAction := D, compatible := hρ }
  have hnt : Nontrivial V := ⟨y, 0, hy₀⟩
  have hne : R.compactCartanHighestWeightSpace Δ D μ ≠ ⊥ := by
    intro h
    rw [h] at hy
    exact hy₀ hy
  exact ⟨F, ⟨inferInstanceAs (FiniteDimensional ℂ V), ⟨hnt, fun S _ => hirr S⟩, hne⟩,
    ⟨y, hy₀, hy, hgen⟩, hirr⟩

end Langlands.RealReductive.RealReductiveGroup
