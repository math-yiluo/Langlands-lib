import Langlands.Endoscopy.Weighted.PairedSplitting

/-! # The paired stable splitting identity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

section Index
variable {V : Type*} [AddCommGroup V]

/-- Adding `N` to `H ≤ K` preserves the index when `N ⊓ K ≤ H`. -/
private theorem relIndex_sup_eq {H K N : AddSubgroup V} (hHK : H ≤ K) (hN : N ⊓ K ≤ H) :
    (H ⊔ N).relIndex (K ⊔ N) = H.relIndex K := by
  let π := QuotientAddGroup.mk' N
  have hk : π.ker = N := QuotientAddGroup.ker_mk' N
  calc (H ⊔ N).relIndex (K ⊔ N) = (H ⊔ π.ker).relIndex (K ⊔ π.ker) := by rw [hk]
    _ = (H.map π).relIndex (K.map π) := (AddSubgroup.relIndex_map_map π H K).symm
    _ = ((H.map π).comap π).relIndex K := (AddSubgroup.relIndex_comap (H.map π) π K).symm
    _ = ((H ⊔ N) ⊓ K).relIndex K := by
      rw [AddSubgroup.comap_map_eq, hk, AddSubgroup.inf_relIndex_right]
    _ = H.relIndex K := by rw [sup_inf_assoc_of_le N hHK, sup_eq_left.mpr hN]

/-- If `K₁` and `K₂` are disjoint, the index of `H₁ ⊔ H₂` in `K₁ ⊔ K₂` is the product
of the indices of `H₁` in `K₁` and of `H₂` in `K₂`. -/
private theorem relIndex_sup_sup {H₁ K₁ H₂ K₂ : AddSubgroup V} (h₁ : H₁ ≤ K₁) (h₂ : H₂ ≤ K₂)
    (hd : Disjoint K₁ K₂) :
    (H₁ ⊔ H₂).relIndex (K₁ ⊔ K₂) = H₁.relIndex K₁ * H₂.relIndex K₂ := by
  rw [← AddSubgroup.relIndex_mul_relIndex (H₁ ⊔ H₂) (K₁ ⊔ H₂) (K₁ ⊔ K₂)
      (sup_le_sup_right h₁ _) (sup_le_sup_left h₂ _),
    relIndex_sup_eq h₁ ((inf_le_inf_right K₁ h₂).trans (hd.symm.le_bot.trans bot_le)),
    sup_comm K₁ H₂, sup_comm K₁ K₂, relIndex_sup_eq h₂ (hd.le_bot.trans bot_le)]

end Index

/-- The paired stable splitting identity `e₁(L,A,B) c_A c_B = c_L e₂(L,A,B)`. -/
theorem pairedSplitting : PairedSplittingStatement := by
  intro ι _ _ E _ _ _ E' _ _ _ D D' f hf X _ _ _ Y _ _ _ V _ P Q hcomm hcomp c L A B
  have hd : D'.d L A B = D.d L A B := LeviSpaces.d_map D D' f hf L A B
  by_cases h0 : D.d L A B = 0
  · simp [LeviSpaces.e, hd, h0]
  obtain ⟨⟨hPd, hPf⟩, ⟨hQd, hQf⟩⟩ := hcomp L A B h0
  obtain ⟨ha, hb, -⟩ := (D.d_ne_zero_iff L A B).mp h0
  -- The common sublattices and the coefficients `c_H` as ratios of their indices.
  let I : ι → AddSubgroup V := fun H => P.lattice H ⊓ Q.lattice H
  have hIP (H : ι) : (I H).relIndex (P.lattice H) = (Q.lattice H).relIndex (P.lattice H) :=
    AddSubgroup.inf_relIndex_left _ _
  have hIQ (H : ι) : (I H).relIndex (Q.lattice H) = (P.lattice H).relIndex (Q.lattice H) :=
    AddSubgroup.inf_relIndex_right _ _
  have hc (H : ι) :
      c H = ((I H).relIndex (Q.lattice H) : ℚ) / ((I H).relIndex (P.lattice H) : ℚ) := by
    simp only [c, relativeIndex, hIP, hIQ]
  have hPA : (I A).relIndex (P.lattice A) ≠ 0 := by
    rw [hIP]; exact (hcomm A).1.relIndex_ne_zero
  have hPB : (I B).relIndex (P.lattice B) ≠ 0 := by
    rw [hIP]; exact (hcomm B).1.relIndex_ne_zero
  have hQA : (I A).relIndex (Q.lattice A) ≠ 0 := by
    rw [hIQ]; exact (hcomm A).2.relIndex_ne_zero
  have hQB : (I B).relIndex (Q.lattice B) ≠ 0 := by
    rw [hIQ]; exact (hcomm B).2.relIndex_ne_zero
  have hδP := hPf.relIndex_ne_zero
  have hδQ := hQf.relIndex_ne_zero
  -- Both indices of `C = I A ⊔ I B` at `L`.
  have hCP : (I A ⊔ I B).relIndex (P.lattice L) =
      (I A).relIndex (P.lattice A) * (I B).relIndex (P.lattice B) *
        (P.lattice A ⊔ P.lattice B).relIndex (P.lattice L) := by
    rw [← relIndex_sup_sup inf_le_left inf_le_left hPd]
    exact (AddSubgroup.relIndex_mul_relIndex _ _ _ (sup_le_sup inf_le_left inf_le_left)
      (sup_le (P.lattice_mono ha) (P.lattice_mono hb))).symm
  have hCQ : (I A ⊔ I B).relIndex (Q.lattice L) =
      (I A).relIndex (Q.lattice A) * (I B).relIndex (Q.lattice B) *
        (Q.lattice A ⊔ Q.lattice B).relIndex (Q.lattice L) := by
    rw [← relIndex_sup_sup inf_le_right inf_le_right hQd]
    exact (AddSubgroup.relIndex_mul_relIndex _ _ _ (sup_le_sup inf_le_right inf_le_right)
      (sup_le (Q.lattice_mono ha) (Q.lattice_mono hb))).symm
  have hcL : c L = ((I A ⊔ I B).relIndex (Q.lattice L) : ℚ) /
      ((I A ⊔ I B).relIndex (P.lattice L) : ℚ) :=
    (relativeIndex_formula V (Q.lattice L) (P.lattice L) (hcomm L)).2 (I A ⊔ I B)
      (sup_le (inf_le_right.trans (Q.lattice_mono ha)) (inf_le_right.trans (Q.lattice_mono hb)))
      (sup_le (inf_le_left.trans (P.lattice_mono ha)) (inf_le_left.trans (P.lattice_mono hb)))
      ⟨by rw [hCQ]; exact mul_ne_zero (mul_ne_zero hQA hQB) hδQ⟩
      ⟨by rw [hCP]; exact mul_ne_zero (mul_ne_zero hPA hPB) hδP⟩
  rw [hcL, hc A, hc B, hCP, hCQ]
  simp only [LeviSpaces.e, hd, P.center_index ha hb hPf, Q.center_index ha hb hQf]
  have h1 : ((I A).relIndex (P.lattice A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPA
  have h2 : ((I B).relIndex (P.lattice B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPB
  have h3 : ((P.lattice A ⊔ P.lattice B).relIndex (P.lattice L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hδP
  have h4 : ((Q.lattice A ⊔ Q.lattice B).relIndex (Q.lattice L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hδQ
  push_cast
  field_simp

end Langlands.Endoscopy.Weighted
