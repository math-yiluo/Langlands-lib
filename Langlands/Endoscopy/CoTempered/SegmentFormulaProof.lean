import Langlands.Endoscopy.CoTempered.SegmentFormula
import Langlands.Endoscopy.CoTempered.StandardParameterProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Character calculation for ordinary segment parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure
open Matrix

universe u g r l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem mul_eq_of_val {a b c d : SL₂}
    (h : ∀ i j, a.val i 0 * b.val 0 j + a.val i 1 * b.val 1 j =
      c.val i 0 * d.val 0 j + c.val i 1 * d.val 1 j) : a * b = c * d := by
  apply Subtype.ext
  change a.val * b.val = c.val * d.val
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h]

private theorem inverse_conjugate (d : SL₂) : ∃ J : SL₂, J * d = d⁻¹ * J := by
  by_cases hc : d.val 1 0 = 0
  · by_cases hb : d.val 0 1 = 0
    · refine ⟨⟨!![0,-1;1,0], by simp [det_fin_two]⟩, ?_⟩
      rw [SpecialLinearGroup.SL2_inv_expl]
      apply mul_eq_of_val
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc]
    · let x := Complex.I * (d.val 1 1 - d.val 0 0) / d.val 0 1
      refine ⟨⟨!![Complex.I,0;x,-Complex.I], by simp [det_fin_two]⟩, ?_⟩
      rw [SpecialLinearGroup.SL2_inv_expl]
      apply mul_eq_of_val
      intro i j
      fin_cases i <;> fin_cases j <;> simp [x] <;> field_simp <;> ring
  · let x := Complex.I * (d.val 1 1 - d.val 0 0) / d.val 1 0
    refine ⟨⟨!![Complex.I,x;0,-Complex.I], by simp [det_fin_two]⟩, ?_⟩
    rw [SpecialLinearGroup.SL2_inv_expl]
    apply mul_eq_of_val
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x] <;> field_simp <;> ring

private theorem character_del_data {n : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (w : weilSubgroup F E) (d : SL₂) : character φ (w,d⁻¹) = character φ (w,d) := by
  obtain ⟨J,hJ⟩ := inverse_conjugate d
  have he : (w,d⁻¹) = (1,J) * (w,d) * (1,J)⁻¹ := by
    ext <;> simp [hJ, mul_assoc]
  rw [he, character, map_mul, map_mul, map_inv]
  exact Matrix.trace_units_conj (φ.val (1,J)) (φ.val (w,d)).val

private theorem half_action (c : Option (QuadraticWeilLift F E)) (w : weilSubgroup F E) :
    ((artinNorm F E).half (blockAction c w)⁻¹ : ℂ) = ((artinNorm F E).half w : ℂ)⁻¹ := by
  have ht : (artinNorm F E).halfCharacter (blockAction c w) =
      (artinNorm F E).halfCharacter w := by
    cases c with
    | none => rfl
    | some s => exact s.halfCharacter_action w
  change ((artinNorm F E).halfCharacter (blockAction c w)⁻¹ : ℂ) =
    ((artinNorm F E).halfCharacter w : ℂ)⁻¹
  rw [map_inv, ht, Units.val_inv_eq_inv_val]

private theorem half_twist (w : weilSubgroup F E) (j : ℤ) :
    (((artinNorm F E).halfCharacter ^ j) w : ℂ) = ((artinNorm F E).half w : ℂ) ^ j := by
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change (ev ((artinNorm F E).halfCharacter ^ j) : ℂ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem segmentFormula : SegmentFormulaStatement.{u,g,r,l} := by
  rintro p _ F E Λ S c weil rep ⟨h,hd⟩
  have tr (s : HalfSegment Λ) (w : weilSubgroup F E) (d : SL₂) :
      character (rep s) (w,d) = ((artinNorm F E).half w : ℂ) ^ s.mid *
        Matrix.trace (weil s.ρ w).val * ∑ j : Fin s.len, GlobalGL.arthurEntry s.len d j j := by
    rw [character, Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Matrix.trace, Finset.mul_sum _ _ (((artinNorm F E).half w : ℂ) ^ s.mid), Finset.sum_mul]
    simp only [Matrix.diag_apply, h, Finset.mul_sum]
  have dual (s : HalfSegment Λ) (_ : s.mid < 0) (z : weilSubgroup F E × SL₂) :
      character (rep ⟨S.dual s.ρ,-s.mid,s.len⟩) z = character (reflect c (rep s)) z := by
    obtain ⟨w,d⟩ := z
    have ha : arg c (w,d) = ((blockAction c w)⁻¹,d⁻¹) := by cases c <;> rfl
    rw [reflect_character, ha, character_del_data, tr, tr, hd, half_action, _root_.inv_zpow,
      _root_.zpow_neg]
  refine ⟨⟨rep,dual⟩,rfl,?_⟩
  rintro ρ a j ⟨w,d⟩
  simp only [tr, HalfSegment.central, zpow_zero, one_mul, half_twist]
  ring

end Langlands.Endoscopy.CoTempered
