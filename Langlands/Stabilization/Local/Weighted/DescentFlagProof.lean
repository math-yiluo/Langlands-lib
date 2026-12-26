import Langlands.Stabilization.Local.Weighted.DescentFlagStatement
import Langlands.Stabilization.Local.Weighted.DescentGeometryProof
import Langlands.LinearAlgebra.GMFamilyCentralSlice
import Langlands.LinearAlgebra.GMFamilyDescentVolume

/-! # Factoring local descent coefficients -/

noncomputable section
open Classical Module Submodule
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted

open GMFamily

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G R M L K P : Submodule ℝ E}

private def orthFrame (A : Submodule ℝ E) (i : Fin (finrank ℝ A)) : E :=
  stdOrthonormalBasis ℝ A i

private theorem orthFrame_mem (A : Submodule ℝ E) (i) : orthFrame A i ∈ A :=
  (stdOrthonormalBasis ℝ A i).property

private theorem orthFrame_volume (A : Submodule ℝ E) : gramVolume (orthFrame A) = 1 := by
  have h : Matrix.gram ℝ (orthFrame A) = 1 :=
    Matrix.gram_eq_one_iff_orthonormal.mpr (stdOrthonormalBasis ℝ A).orthonormal
  rw [gramVolume_eq_sqrt_det, h, Matrix.det_one, Real.sqrt_one]

private theorem factor_dim {A B C : Submodule ℝ E} (h : measureFactor A B C ≠ 0) :
    finrank ℝ A + finrank ℝ B = finrank ℝ C := by
  by_contra h'
  exact h (ite_eq_right h')

private theorem gramVolume_orthFrame_join {A B C : Submodule ℝ E}
    (hd : finrank ℝ A + finrank ℝ B = finrank ℝ C) :
    gramVolume (Sum.elim (orthFrame A) (orthFrame B)) = measureFactor A B C := by
  rw [measureFactor, ite_eq_left hd]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem gramVolume_assoc {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (a : ι → E) (b : κ → E) (c : ν → E) :
    gramVolume (Sum.elim (Sum.elim a b) c) = gramVolume (Sum.elim a (Sum.elim b c)) := by
  rw [← gramVolume_reindex (Equiv.sumAssoc ι κ ν) (Sum.elim a (Sum.elim b c))]
  congr 1
  funext i
  rcases i with (i | i) | i <;> rfl

private theorem gramVolume_orthogonal_split {U W V X T : Submodule ℝ E}
    (hW : W ≤ X) (hV : V ≤ X) (hWV : W ≤ Vᗮ)
    (hd : finrank ℝ W + finrank ℝ V = finrank ℝ X)
    (ht : finrank ℝ U + finrank ℝ X = finrank ℝ T) :
    gramVolume (Sum.elim (orthFrame U) (Sum.elim (orthFrame W) (orthFrame V))) =
    measureFactor U X T := by
  let f := Sum.elim (orthFrame W) (orthFrame V)
  have hf : gramVolume f = 1 := by
    have h (i j) : ⟪orthFrame W i, orthFrame V j⟫ = 0 :=
      (Submodule.mem_orthogonal' V _).mp (hWV (orthFrame_mem W i)) _ (orthFrame_mem V j)
    unfold f
    rw [gramVolume_sumElim_of_orthogonal _ _ h, orthFrame_volume,
      orthFrame_volume, mul_one]
  have hm (i) : f i ∈ X := by
    cases i with
    | inl i => exact hW (orthFrame_mem W i)
    | inr i => exact hV (orthFrame_mem V i)
  let g := fun i => (⟨f i, hm i⟩ : X)
  have hg : gramVolume g = 1 := hf
  have hi := (gramVolume_ne_zero_iff g).mp (by rw [hg]; exact one_ne_zero)
  let b := basisOfLinearIndependentOfCardEqFinrank' g hi (by simp [hd])
  have hb : ⇑b = g := by simp [b]
  have h := gramVolume_sum_eq_measureFactor (stdOrthonormalBasis ℝ U).toBasis b ht
  rw [hb, hg, mul_one, show gramVolume ⇑(stdOrthonormalBasis ℝ U).toBasis = 1 from
    orthFrame_volume U, mul_one] at h
  exact h

private theorem project_relative (hPR : P ≤ R) {x : E} (hx : x ∈ R) :
    (R ⊓ Pᗮ : Submodule ℝ E)ᗮ.starProjection x = P.starProjection x := by
  apply eq_starProjection_of_mem_orthogonal
  · exact orthogonal_le (inf_le_right : R ⊓ Pᗮ ≤ Pᗮ) (P.le_orthogonal_orthogonal
      (P.starProjection_apply_mem x))
  · rw [orthogonal_orthogonal]
    exact ⟨R.sub_mem hx (hPR (P.starProjection_apply_mem x)), sub_starProjection_mem_orthogonal _⟩

private theorem factor_nonzero (hLK : L ≤ K) (hKR : K ≤ R) (hPM : P ≤ M)
    (hPK : P ≤ K) (hMR : M ≤ R) (h₁ : descentD P R M K ≠ 0)
    (h₂ : descentD G K P L ≠ 0) (h₃ : descentD G R M L ≠ 0) :
    descentD P R M K * descentD G K P L = descentD G R M L := by
  let U := R ⊓ Mᗮ
  let W := R ⊓ Kᗮ
  let V := K ⊓ Lᗮ
  let X := R ⊓ Lᗮ
  let Y := R ⊓ Pᗮ
  have hWV : W ≤ Vᗮ := inf_le_right.trans (orthogonal_le (inf_le_left : V ≤ K))
  have hd : finrank ℝ W + finrank ℝ V = finrank ℝ X := by
    have ha := finrank_add_inf_finrank_orthogonal hLK
    have hb := finrank_add_inf_finrank_orthogonal hKR
    have hc := finrank_add_inf_finrank_orthogonal (hLK.trans hKR)
    rw [inf_comm] at ha hb hc
    unfold W V X
    omega
  have hdim : finrank ℝ U + finrank ℝ W = finrank ℝ Y := factor_dim h₁
  have hY : gramVolume (Sum.elim (orthFrame U) (orthFrame W)) = descentD P R M K :=
    gramVolume_orthFrame_join hdim
  have hm (i) : Sum.elim (orthFrame U) (orthFrame W) i ∈ Y := by
    cases i with
    | inl i => exact (inf_le_inf_left R (orthogonal_le hPM)) (orthFrame_mem U i)
    | inr i => exact (inf_le_inf_left R (orthogonal_le hPK)) (orthFrame_mem W i)
  have hi := (gramVolume_ne_zero_iff _).mp (hY.trans_ne h₁)
  have hw (j) : orthFrame V j ∈ K := (orthFrame_mem V j).1
  have hp (j) : orthFrame V j - Y.starProjection (orthFrame V j) =
      (K ⊓ Pᗮ : Submodule ℝ E)ᗮ.starProjection (orthFrame V j) := by
    rw [← starProjection_orthogonal_val, project_relative (hPM.trans hMR) (hKR (hw j)),
      project_relative hPK (hw j)]
  have hvol : gramVolume (Sum.elim (orthFrame U) (Sum.elim (orthFrame W) (orthFrame V))) =
      descentD G R M L := gramVolume_orthogonal_split (inf_le_inf_left R (orthogonal_le hLK))
        (inf_le_inf_right _ hKR) hWV hd (factor_dim h₃)
  rw [← gramVolume_assoc, gramVolume_sumElim_sub_starProjection Y _ hm hi
    (by simp [hdim]), hY, show (fun j => orthFrame V j - Y.starProjection (orthFrame V j)) =
      (fun j => (K ⊓ Pᗮ : Submodule ℝ E)ᗮ.starProjection (orthFrame V j)) from funext hp,
    ← gramVolume_join_orthogonalProjection _ (stdOrthonormalBasis ℝ (K ⊓ Pᗮ : Submodule ℝ E))] at hvol
  exact (congrArg (descentD P R M K * ·) (gramVolume_orthFrame_join (factor_dim h₂)).symm).trans hvol

/-- The split component of the intermediate Levi is forced by the first factor. -/
theorem descentD_flag (hGL : G ≤ L) (hLK : L ≤ K) (hKR : K ≤ R) (hGP : G ≤ P)
    (hPM : P ≤ M) (hPK : P ≤ K) (hMR : M ≤ R) :
    descentD P R M K * descentD G K P L = (if M ⊓ K = P then descentD G R M L else 0) := by
  have a := descentD_ne_zero_iff hPM hMR hPK hKR
  have b := descentD_ne_zero_iff hGP hPK hGL hLK
  have c := descentD_ne_zero_iff (hGP.trans hPM) hMR hGL (hLK.trans hKR)
  by_cases hp : M ⊓ K = P
  · rw [ite_eq_left hp]
    have h₁ : P ⊓ L = M ⊓ L := by rw [← hp, inf_assoc, inf_of_le_right hLK]
    have h₂ : P ⊔ L = (M ⊔ L) ⊓ K := by
      rw [← hp, sup_comm, sup_comm M, ← sup_inf_assoc_of_le M hLK]
    by_cases h : descentD G R M L = 0
    · rw [h]
      by_contra hn
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨hPL, hsup⟩ := b.mp hb
      refine (c.mpr ⟨h₁.symm.trans hPL, ?_⟩) h
      rw [← (a.mp ha).2, ← hsup, ← sup_assoc, sup_of_le_left hPM]
    · obtain ⟨he, hf⟩ := c.mp h
      have hMK : M ⊔ K = R := le_antisymm (sup_le hMR hKR)
        (hf.ge.trans (sup_le_sup_left hLK M))
      exact factor_nonzero hLK hKR hPM hPK hMR (a.mpr ⟨hp, hMK⟩)
        (b.mpr ⟨h₁.trans he, by rw [h₂, hf, inf_of_le_right hKR]⟩) h
  · have h : descentD P R M K = 0 := by_contra fun hn => hp (a.mp hn).1
    rw [ite_eq_right hp, h, zero_mul]

private theorem center_flag {H : Type*} [CommGroup H] {ZG ZM ZL ZK ZP : Subgroup H}
    (hGP : ZG ≤ ZP) (hPM : ZP ≤ ZM) (hK : ZK = ZP ⊔ ZL) :
    ZP.relIndex (ZM ⊓ ZK) * ZG.relIndex (ZP ⊓ ZL) = ZG.relIndex (ZM ⊓ ZL) := by
  have h := Subgroup.relIndex_inf_mul_relIndex ZG ZP (ZM ⊓ ZL)
  rw [inf_of_le_left hGP, ← inf_assoc, inf_of_le_left hPM] at h
  rw [hK, inf_comm ZM, sup_inf_assoc_of_le ZL hPM, Subgroup.relIndex_sup_left,
    inf_comm ZL, mul_comm]
  exact h

theorem descentFlagLaws : DescentFlagLaws.{u, v} := by
  intro E _ _ _ G R M L K P hGL hLK hKR hGP hPM hPK hMR
  have hd := descentD_flag hGL hLK hKR hGP hPM hPK hMR
  refine ⟨hd, ?_⟩
  intro H _ ZG ZM ZL ZK ZP hzG hzP hzK
  rw [(descentGeometryLaws E P R M K hPM hMR hPK hKR).2.2.2,
      (descentGeometryLaws E G K P L hGP hPK hGL hLK).2.2.2,
      (descentGeometryLaws E G R M L (hGP.trans hPM) hMR hGL (hLK.trans hKR)).2.2.2,
      div_mul_div_comm, hd]
  by_cases h : M ⊓ K = P
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h' : descentD G K P L = 0
    · rw [h', mul_zero, ite_eq_left h] at hd
      rw [← hd, zero_div, zero_div]
    · rw [← Nat.cast_mul, center_flag hzG hzP (hzK h')]
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

end Langlands.Stabilization.Local.Weighted
