import Langlands.Endoscopy.Parameter.PairwiseGamma
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder

/-! # Independence of the pairwise sign from ordering and quadratic lift -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}

private theorem twice_pairs (f : Fin t → Fin t → ℤ) (hf : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, f i j) = ∑ i, ∑ j, if i = j then 0 else f i j := by
  have he (i : Fin t) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  simp only [he, Finset.sum_filter, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt, hf j i]

private theorem perm_pairs (f : Fin t → Fin t → ℤ) (hf : ∀ i j, f i j = f j i)
    (e : Equiv.Perm (Fin t)) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f (e i) (e j)) = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [twice_pairs (fun i j => f (e i) (e j)) (fun i j => hf (e i) (e j)), twice_pairs f hf]
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  simp only [EmbeddingLike.apply_eq_iff_eq]

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E) (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)

theorem associatedArtinRep_conjugateTensor : associatedArtinRep (s.conjugateTensor A B) =
    tensorL (associatedArtinRep A) (s.conjugateL (associatedArtinRep B)) := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨w,d⟩
  change tensorGL (A.val ((w,d),(artinNorm F E).diagonal w),
    B.val ((s.action w,d),(artinNorm F E).diagonal w)) = tensorGL
      (A.val ((w,d),(artinNorm F E).diagonal w), B.val ((s.action w,d),(artinNorm F E).diagonal (s.action w)))
  rw [s.diagonal_action]

theorem pairExponent_eq : s.pairExponent.{u,v} A B =
    s.conjugateTensorOrder.{u,v} (associatedArtinRep (diagonalA A)) (associatedArtinRep (diagonalA B)) -
    s.conjugateTensorOrder.{u,v} (associatedArtinRep (swapRep A)) (associatedArtinRep (swapRep B)) := by
  unfold pairExponent pairNumerator pairDenominator conjugateTensorOrder
  rw [associatedArtinRep_conjugateTensor, associatedArtinRep_conjugateTensor]

theorem pairExponent_comm : s.pairExponent.{u,v} A B = s.pairExponent.{u,v} B A := by
  rw [pairExponent_eq, pairExponent_eq, s.conjugateTensorOrder_comm _ _,
    s.conjugateTensorOrder_comm (associatedArtinRep (swapRep A)) _]

theorem pairExponent_lift (r : QuadraticWeilLift F E) :
    r.pairExponent.{u,v} A B = s.pairExponent.{u,v} A B := by
  rw [pairExponent_eq, pairExponent_eq, conjugateTensorOrder_lift _ _ s r,
    conjugateTensorOrder_lift _ _ s r]

variable {d : Fin t → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))

/-- The integer exponent governing the product of pairwise signs. -/
def pairSum : ℤ := ∑ i, ∑ j ∈ Finset.Ioi i, s.pairExponent.{u,v} (X i) (X j)

theorem pairSum_perm (e : Equiv.Perm (Fin t)) :
    s.pairSum.{u,v} (d := d ∘ e) (fun i => X (e i)) = s.pairSum.{u,v} X :=
  perm_pairs (fun i j => s.pairExponent.{u,v} (X i) (X j)) (fun _ _ => s.pairExponent_comm _ _) e

theorem pairSum_lift (r : QuadraticWeilLift F E) : r.pairSum.{u,v} X = s.pairSum.{u,v} X := by
  unfold pairSum
  simp_rw [pairExponent_lift s _ _ r]

theorem pairProduct_reorder (r : QuadraticWeilLift F E) (e : Equiv.Perm (Fin t))
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (hM : ParityMatrixStatement.{u})
    {a : ℂ} (h : ∀ i, HasParity s.aData (X i).val a) :
    ExtendsAtZero (fun z => ∏ i, ∏ j ∈ Finset.Ioi i, s.pairRatio.{u,v} (X (e i)) (X (e j)) ψ μ z)
      ((-1 : ℂ) ^ r.pairSum.{u,v} X) := by
  rw [pairSum_lift s X r, ← pairSum_perm s X e]
  exact s.pairProduct_order ψ μ hM (d := d ∘ e) (fun i => X (e i)) (fun i => h (e i))

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
