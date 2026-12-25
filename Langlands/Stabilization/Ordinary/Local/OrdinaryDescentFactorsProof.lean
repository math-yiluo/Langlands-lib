import Langlands.Stabilization.Ordinary.Local.OrdinaryDescentFactors
import Langlands.LinearAlgebra.GMFamilySplittingMeasures

/-! # The two complementary-space criteria for descent -/

open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Ordinary.Local

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem disjoint_relative_iff {U W V : Submodule ℝ E} (hu : U ≤ V) (hw : W ≤ V) :
    Disjoint (Uᗮ ⊓ V) (Wᗮ ⊓ V) ↔ U ⊔ W = V := by
  rw [disjoint_iff, inf_inf_inf_comm, inf_idem, Submodule.inf_orthogonal]
  constructor
  · intro eq
    simpa only [eq, sup_bot_eq] using
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (sup_le hu hw)
  · rintro rfl
    rw [inf_comm, Submodule.inf_orthogonal_eq_bot]

private theorem complementary_relative_iff {U W V : Submodule ℝ E} (hu : U ≤ V) (hw : W ≤ V) :
    (Disjoint (Uᗮ ⊓ V) (Wᗮ ⊓ V) ∧ (Uᗮ ⊓ V) ⊔ (Wᗮ ⊓ V) = V) ↔
      Disjoint U W ∧ U ⊔ W = V := by
  have h := disjoint_relative_iff (inf_le_right : Uᗮ ⊓ V ≤ V) (inf_le_right : Wᗮ ⊓ V ≤ V)
  rw [Submodule.orthogonal_inf_orthogonal_inf_of_le hu,
    Submodule.orthogonal_inf_orthogonal_inf_of_le hw] at h
  rw [disjoint_relative_iff hu hw, ← h, and_comm]

private theorem orthogonal_slice {G M R : Submodule ℝ E} (h : G ≤ M) :
    (M ⊓ Gᗮ)ᗮ ⊓ (R ⊓ Gᗮ) = R ⊓ Mᗮ := by
  rw [inf_comm R, ← inf_assoc, Submodule.inf_orthogonal, sup_comm, inf_comm M,
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h, inf_comm]

/-- Orthogonal complementation exchanges the two direct sum tests. -/
theorem ordinaryDescentFactors : OrdinaryDescentFactorsStatement.{u,v} := by
  intro E _ _ _ G R M L hGM hMR hGL hLR
  have hc := complementary_relative_iff (inf_le_inf_right Gᗮ hMR) (inf_le_inf_right Gᗮ hLR)
  rw [orthogonal_slice hGM, orthogonal_slice hGL] at hc
  have hd : descentD G R M L ≠ 0 ↔ DescentComplementary G R M L :=
    (GMFamily.measureFactor_ne_zero_iff (inf_le_inf_left R (Submodule.orthogonal_le hGM))
      (inf_le_inf_left R (Submodule.orthogonal_le hGL))).trans hc
  have he (H : Type v) [Group H] (ZG ZM ZL : Subgroup H) :
      descentE G R M L ZG ZM ZL = descentD G R M L / (ZG.relIndex (ZM ⊓ ZL) : ℝ) := by
    unfold descentE
    split
    · rfl
    next h => rw [not_ne_iff.mp (mt hd.mp h), zero_div]
  refine ⟨hd, he, ?_⟩
  intro hlt hLG
  subst L
  have hz : descentD G R M G = 0 := by
    by_contra hn
    have h := (hd.mp hn).2
    rw [Submodule.inf_orthogonal_eq_bot, sup_bot_eq] at h
    apply hlt.ne
    have hm := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hGM
    have hr := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hGM.trans hMR)
    rw [inf_comm Gᗮ, h, inf_comm R] at hm
    exact hm.symm.trans hr
  exact ⟨hz, fun H _ ZG ZM ZL => by rw [he, hz, zero_div]⟩

end Langlands.Stabilization.Ordinary.Local
