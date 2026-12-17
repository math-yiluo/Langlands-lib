import Langlands.Endoscopy.Weighted.FixedCenterIndices
import Mathlib.Algebra.Group.Subgroup.Order

/-! # Comparing the fixed centre indices in twisted descent -/

namespace Langlands.Endoscopy.Weighted

open Subgroup

universe u v
variable {T : Type u} {Tbar : Type v} [CommGroup T] [CommGroup Tbar]

namespace FixedCenterDiagram

private lemma restrict_index {H K : Subgroup T} (L : Subgroup T) (h : L ≤ K) :
    (H ⊓ K).relIndex L = H.relIndex L := by
  rw [← inf_relIndex_right (H ⊓ K) L, inf_assoc, inf_eq_right.mpr h, inf_relIndex_right]

private lemma enlarge_index {H K : Subgroup T} (L : Subgroup T) (h : K ≤ H) :
    H.relIndex (K ⊔ L) = H.relIndex L := by
  rw [← relIndex_sup_left (K ⊔ L) H, ← sup_assoc, sup_eq_left.mpr h, relIndex_sup_left]

variable (D : FixedCenterDiagram T Tbar)

private lemma C_le_fixedG : D.C ≤ D.fixedG := by
  have h : D.C ≤ D.G ⊓ D.M' := inf_le_inf_left _ D.V_le
  rw [D.G_inter] at h
  exact h.trans inf_le_left

private lemma C_le_Lε : D.C ≤ D.Lε := by
  have h : D.C ≤ D.G ⊓ D.M' := inf_le_inf_left _ D.V_le
  rw [← D.Gs_inter] at h
  exact h.trans (inf_le_right.trans (D.Gs_le.trans inf_le_left))

/-- The fibre is the first step of the tower inside `P ⊓ V`. -/
private lemma fiber_eq : D.fiberIndex = D.C.relIndex (D.barL.comap D.τ ⊓ D.V) := by
  have hC : D.C = D.fixedG ⊓ D.V :=
    le_antisymm (le_inf D.C_le_fixedG inf_le_right) (inf_le_inf_right _ D.fixedG_le)
  rw [fiberIndex, D.fixedM_eq, inf_comm, sup_inf_assoc_of_le _ D.τ_fixedG,
    relIndex_sup_left, inf_comm, hC, restrict_index _ inf_le_right]

/-- The two barred centre products transport the middle index through `τ`. -/
private lemma barred_product :
    D.C.relIndex (D.P ⊓ D.V) * D.barR.relIndex D.barH =
      D.barL.relIndex D.barLs * D.fiberIndex := by
  have him : (D.P ⊓ D.V).map D.τ = D.V.map D.τ ⊓ D.barLs := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
      exact ⟨⟨x, hv, rfl⟩, hx⟩
    · rintro ⟨⟨x, hv, rfl⟩, hx⟩
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  have hbar : (D.barL.comap D.τ).relIndex (D.P ⊓ D.V) * D.barR.relIndex D.barH =
      D.barL.relIndex D.barLs := by
    have hLR : D.barL ≤ D.barR := D.barR_eq ▸ le_sup_left
    have h := relIndex_inf_mul_relIndex D.barL D.barR D.barLs
    rw [inf_eq_left.mpr hLR, D.barR_eq, sup_inf_assoc_of_le _ D.barL_le,
      relIndex_sup_left] at h
    rw [relIndex_comap, him, D.barH_eq, relIndex_sup_right, D.barR_eq]
    exact h
  have hCP : D.C ≤ D.barL.comap D.τ ⊓ D.V :=
    le_inf (D.C_le_fixedG.trans D.τ_fixedG) inf_le_right
  have hPP : D.barL.comap D.τ ⊓ D.V ≤ D.P ⊓ D.V :=
    inf_le_inf_right _ (comap_mono D.barL_le)
  rw [← relIndex_mul_relIndex _ _ _ hCP hPP, ← D.fiber_eq,
    restrict_index _ inf_le_right, mul_assoc, hbar, mul_comm]

private lemma V_le_M : D.V ≤ D.M := by
  apply le_trans _ D.fixedM_le
  rw [D.fixedM_eq]
  exact le_sup_right

/-- Compute the index in `Lε ⊓ M'` first through `Gs`, then through its
intersection with `M`. -/
private lemma epsilon_product :
    D.G.relIndex D.Gs * D.Gs.relIndex (D.Lε ⊓ D.M') =
      D.C.relIndex (D.Lε ⊓ D.V) * D.M.relIndex D.M' := by
  have hVθ : D.V ≤ D.thetaTorus := by
    have h := le_inf D.V_le_M D.V_le
    rw [D.M_inter] at h
    exact h.trans inf_le_right
  have hM : D.M ⊓ D.M' = (D.G ⊓ D.M') ⊔ D.V := by
    rw [D.M_inter, D.G_inter, D.fixedM_eq, sup_comm D.fixedG,
      sup_inf_assoc_of_le _ hVθ, sup_comm]
  have hM' : D.M' = D.V ⊔ (D.Lε ⊓ D.M') := by
    have h : D.Mε = D.V ⊔ D.Lε := by
      rw [D.Mε_eq, D.T₀_eq, sup_left_comm, sup_eq_left.mpr D.U_le]
    calc
      D.M' = D.Mε ⊓ D.M' := (inf_eq_right.mpr D.M'_le).symm
      _ = _ := by rw [h, sup_inf_assoc_of_le _ D.V_le]
  have hN : D.G ⊓ D.M' ≤ D.Lε ⊓ D.M' := by
    rw [← D.Gs_inter]
    exact inf_le_right.trans D.Gs_le
  have hME : D.M ⊓ (D.Lε ⊓ D.M') = (D.G ⊓ D.M') ⊔ (D.Lε ⊓ D.V) := by
    rw [inf_left_comm, hM, inf_comm D.Lε, sup_inf_assoc_of_le _ (hN.trans inf_le_left),
      inf_comm D.V]
  have hNM : D.G ⊓ D.M' ≤ D.M := by
    apply le_trans _ (inf_le_left : D.M ⊓ D.M' ≤ D.M)
    rw [hM]
    exact le_sup_left
  have h := relIndex_inf_mul_relIndex (D.G ⊓ D.M') D.M (D.Lε ⊓ D.M')
  rw [inf_eq_left.mpr hNM, hME, relIndex_sup_left,
    restrict_index _ (inf_le_right.trans D.V_le), ← enlarge_index _ D.V_le_M, ← hM'] at h
  rw [← inf_relIndex_right D.G D.Gs, relIndex_mul_relIndex _ _ _ inf_le_right D.Gs_le,
    D.Gs_inter, C, restrict_index (H := D.G) (K := D.V) _ inf_le_right]
  exact h.symm

/-- Compare the towers from `U ⊓ C` to `Z ⊓ V` through `C` and through `U ⊓ V`. -/
private lemma index_towers {Z : Subgroup T} (hU : D.U ≤ Z) (hC : D.C ≤ Z) :
    (D.U ⊓ D.C).relIndex D.C * D.C.relIndex (Z ⊓ D.V) =
      (D.U ⊓ D.C).relIndex (D.U ⊓ D.V) * D.U.relIndex (Z ⊓ D.T₀) := by
  have hUV : D.U ⊓ (Z ⊓ D.V) = D.U ⊓ D.V := by
    rw [← inf_assoc, inf_eq_left.mpr hU]
  have hCV : D.C ≤ D.V := inf_le_right
  rw [D.T₀_eq, ← inf_sup_assoc_of_le _ hU, relIndex_sup_right,
    ← inf_relIndex_right D.U (Z ⊓ D.V), hUV,
    relIndex_mul_relIndex _ _ _ inf_le_right (le_inf hC hCV),
    relIndex_mul_relIndex _ _ _ (inf_le_inf_left _ hCV) (inf_le_inf_right _ hU)]

private lemma factor_eq {Z : Subgroup T} (hU : D.U ≤ Z) (hC : D.C ≤ Z)
    (hs : (D.U ⊓ D.C).relIndex D.C ≠ 0) :
    (D.C.relIndex (Z ⊓ D.V) : ℝ)⁻¹ = (D.U.relIndex (Z ⊓ D.T₀) : ℝ)⁻¹ * D.commonFactor := by
  rw [commonFactor, ← mul_assoc, ← mul_inv_rev, ← Nat.cast_mul, ← D.index_towers hU hC,
    Nat.cast_mul, mul_inv_rev, inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr hs)]

end FixedCenterDiagram

/-- The common factors in (17) and (19) cancel, giving (20) with the full
pulled-back centre. -/
theorem fixedCenterIndices (T : Type u) (Tbar : Type v) [CommGroup T] [CommGroup Tbar] :
    FixedCenterIndicesStatement T Tbar := by
  intro D hV hU hL hf
  have hUP : D.U ≤ D.P := D.τ_U
  have hCP : D.C ≤ D.P := D.C_le_fixedG.trans (D.τ_fixedG.trans (comap_mono D.barL_le))
  have hUT : D.U ≤ D.T₀ := D.T₀_eq ▸ le_sup_right
  have hM : D.M.relIndex D.M' ≠ 0 := mt (relIndex_eq_zero_of_le_left D.V_le_M) hV
  have hs : (D.U ⊓ D.C).relIndex D.C ≠ 0 := by
    rw [inf_relIndex_right]
    exact mt (relIndex_eq_zero_of_le_right D.C_le_Lε) hU
  have hB : D.U.relIndex D.B ≠ 0 := mt (relIndex_eq_zero_of_le_right inf_le_left) hU
  obtain ⟨hP, hR⟩ := mul_ne_zero_iff.mp (D.barred_product.symm ▸ mul_ne_zero hL hf :
    D.C.relIndex (D.P ⊓ D.V) * D.barR.relIndex D.barH ≠ 0)
  obtain ⟨ht, hA⟩ := mul_ne_zero_iff.mp (D.index_towers hUP hCP ▸ mul_ne_zero hs hP :
    (D.U ⊓ D.C).relIndex (D.U ⊓ D.V) * D.U.relIndex D.A ≠ 0)
  have hε : D.C.relIndex (D.Lε ⊓ D.V) ≠ 0 := by
    have h := mul_ne_zero ht hB
    unfold FixedCenterDiagram.B at h
    rw [← D.index_towers D.U_le D.C_le_Lε] at h
    exact (mul_ne_zero_iff.mp h).2
  have hGs : D.Gs.relIndex (D.Lε ⊓ D.M') ≠ 0 := by
    have h := mul_ne_zero hε hM
    rw [← D.epsilon_product] at h
    exact (mul_ne_zero_iff.mp h).2
  refine ⟨hGs, le_inf hUP hUT, le_inf D.U_le hUT, ⟨hA⟩, ⟨hB⟩, ?_⟩
  intro d hd
  have hi : D.cI d = d * (D.U.relIndex D.A : ℝ)⁻¹ * D.commonFactor := by
    rw [FixedCenterDiagram.cI, mul_div_assoc, div_div, ← Nat.cast_mul, ← D.barred_product,
      Nat.cast_mul, mul_comm (D.C.relIndex (D.P ⊓ D.V) : ℝ), div_mul_eq_div_div,
      div_self (Nat.cast_ne_zero.mpr hR), one_div, D.factor_eq hUP hCP hs, ← mul_assoc]
    rfl
  have hj : D.cJ d = d * (D.U.relIndex D.B : ℝ)⁻¹ * D.commonFactor := by
    rw [FixedCenterDiagram.cJ, ← mul_div_mul_comm, ← Nat.cast_mul, D.epsilon_product,
      Nat.cast_mul, mul_comm (D.M.relIndex D.M' : ℝ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hM),
      div_eq_mul_inv, D.factor_eq D.U_le D.C_le_Lε hs, ← mul_assoc]
    rfl
  have hk : D.commonFactor ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr ht)) (Nat.cast_ne_zero.mpr hs)
  refine ⟨hi, hj, ?_, ?_⟩
  · rw [hj]
    exact mul_ne_zero (mul_ne_zero hd (inv_ne_zero (Nat.cast_ne_zero.mpr hB))) hk
  · rw [hi, hj, mul_div_mul_right _ _ hk, mul_div_mul_left _ _ hd, inv_div_inv,
      div_eq_mul_inv, mul_comm]

end Langlands.Endoscopy.Weighted
