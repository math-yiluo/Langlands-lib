import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Mathlib.Algebra.Module.Submodule.Union

/-! # Existence of a positive system for a θ-stable Cartan subalgebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- A Cartan subalgebra has finitely many complex roots. -/
theorem finite_cartanRoots (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    Set.Finite {α : 𝔥 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔥 α} := by
  exact (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (R.iSupIndep_cartanRootSpace h𝔥)).subset fun _ h => h.2

private theorem isCartanRoot_neg (h𝔥 : R.IsThetaStableCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) : R.IsCartanRoot 𝔥 (-α) := by
  refine ⟨neg_ne_zero.mpr hα.1, ?_⟩
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.2
  obtain ⟨hD, hXD⟩ := complexDagger_mem_neg_and_ne_zero (daggerLie_mem_of_isThetaStableCartan h𝔥) hX hX0
  exact (R.cartanRootSpace 𝔥 (-α)).ne_bot_iff.mpr ⟨R.complexDagger X, hD, by
    intro h
    exact hXD (by simp [h])⟩

/-- Every θ-stable Cartan subalgebra has a system of positive complex roots. -/
theorem exists_isCartanPositiveSystem (h𝔥 : R.IsThetaStableCartan 𝔥) :
    ∃ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P := by
  classical
  have hfin := finite_cartanRoots h𝔥.1
  let : Finite {α : 𝔥 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔥 α} := hfin.to_subtype
  obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun α : {α : 𝔥 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔥 α} => α.val) (fun α => α.2.1)
  let P := hfin.toFinset.filter (fun α => 0 < ℓ α)
  have hP (α : 𝔥 →ₗ[ℝ] ℂ) : α ∈ P ↔ R.IsCartanRoot 𝔥 α ∧ 0 < ℓ α := by
    simp [P]
  refine ⟨P, fun α => ?_, fun α ha hn => ?_, fun α ha β hb hs => ?_⟩
  · simp only [hP]
    constructor
    · intro ha
      rcases lt_or_gt_of_ne (hℓ ⟨α, ha⟩) with hn | hp
      · exact Or.inr ⟨isCartanRoot_neg h𝔥 ha, by rw [map_neg]; linarith⟩
      · exact Or.inl ⟨ha, hp⟩
    · rintro (⟨ha, -⟩ | ⟨hn, -⟩)
      · exact ha
      · simpa only [neg_neg] using isCartanRoot_neg h𝔥 hn
  · have hpos := ((hP α).mp ha).2
    have hneg := ((hP (-α)).mp hn).2
    rw [map_neg] at hneg
    linarith
  · exact (hP (α + β)).mpr ⟨hs, by
      rw [map_add]
      exact add_pos ((hP α).mp ha).2 ((hP β).mp hb).2⟩

end Langlands.RealReductive.RealReductiveGroup
