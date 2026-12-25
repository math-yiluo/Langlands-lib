import Langlands.Endoscopy.Classification.LateExtraction

/-! # The auxiliary coefficient calculation -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v j a

namespace Late.Slice
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind}
    {Test : Type v} {Label : Type j} {Aux : Type a}
    (R : Slice s k Test Label Aux)

theorem coefficients_of_compared (hi : LinearIndependent ℂ R.trace)
    (hp : R.Prescribed) (hc : R.Compared) (hv : ∀ f, R.proper f = 0) : R.Coefficients := by
  let _ := Fintype.ofFinite (components s k)
  intro ξ f
  have h : R.main f = scalar (s := s) (k := k) • ∑ y : components s k,
      (R.epsilon y * R.distinguished y f) • R.auxiliary y := by
    apply hi
    simpa only [hv, add_zero, map_smul, map_sum] using hc f
  rw [h, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [hp ξ y, AddChar.mul_apply, AddChar.inv_apply, mul_mul_mul_comm,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul, mul_comm]

theorem unsigned_of_coefficients (h : R.Coefficients) : R.Unsigned := by
  let _ := Fintype.ofFinite (components s k)
  intro f
  have hξ (ξ : AddChar (components s k) ℂ) := h ξ f
  simp only [hξ, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hn : (Fintype.card (components s k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [← Finset.sum_mul, AddChar.sum_apply_eq_ite, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, scalar, Nat.card_eq_fintype_card]
  rw [mul_assoc, inv_mul_cancel_left₀ hn]

end Late.Slice

theorem lateExtraction : LateExtractionStatement.{u,v,j,a} := by
  intro E _ _ _ c s k Test Label Aux R hi hp hc hv
  have h := R.coefficients_of_compared hi hp hc hv
  exact ⟨h, R.unsigned_of_coefficients h⟩

end Langlands.Endoscopy.Classification
