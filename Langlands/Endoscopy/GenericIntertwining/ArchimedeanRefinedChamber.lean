import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInnerRadical

/-! # Comparing the two-step chamber with the complete linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2

open Langlands.RealReductive Langlands.Shimura SmoothModel SelfDualBlocks Module

variable {n : ℕ} {K : Type} [RCLike K] {i j : Fin n} (h : i ≠ j)
  [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R (merge i j)) (Q : FlagPair P.pair.zeroLevi (order i j)) (S : FlagPair R completeLabel)

include h in
theorem centralizer_diag (Y : Matrix (Fin n) (Fin n) K)
    (hc : ∀ H ∈ (P.pair.refinement Q.pair).splitPart, H * Y = Y * H) : Y.IsDiag := by
  have out : P.pair.splitPart ≤ (P.pair.refinement Q.pair).splitPart := le_sup_right
  have inn : Q.pair.splitPart ≤ (P.pair.refinement Q.pair).splitPart := le_sup_left
  have ho := (P.commute_iff Y).mp (hc _ (out P.pair.regular_mem))
  have hi := (Q.commute_iff Y).mp (hc _ (inn Q.pair.regular_mem))
  intro a b hab
  by_cases e : merge i j a = merge i j b
  · apply hi
    rcases merge_cases e with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hab he).elim
    · exact (order_lt h).ne
    · exact (order_lt h).ne'
  exact ho _ _ e

omit [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)] in
private theorem diag_mul {X Y : Matrix (Fin n) (Fin n) K} (hx : X.IsDiag) (hy : Y.IsDiag) :
    X * Y = Y * X := by
  rw [← hx.diagonal_diag,← hy.diagonal_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

include h in
theorem refined_split : S.pair.splitPart = (P.pair.refinement Q.pair).splitPart := by
  let V := P.pair.refinement Q.pair
  have hs : ∀ X ∈ S.pair.splitPart, X.IsDiag := fun X hx =>
    (S.scalar_of_injective completeLabel_strictMono.injective X hx).1
  apply le_antisymm
  · intro X hx
    refine V.mem_splitPart X (S.pair.splitPart_le hx) (S.pair.dagger_eq _ hx) ?_
    exact fun Y _ hy => diag_mul (hs X hx) (centralizer_diag h P Q Y hy)
  · intro X hx
    refine S.complete_minimal _ (V.splitPart_le hx) (V.dagger_eq X hx) ?_
    have hd := centralizer_diag h P Q X (fun H hH => V.commute H hH X hx)
    exact fun Y hy => diag_mul (hs _ hy) hd

/-- Identity representative from the complete flag to the two-step refinement. -/
def refineLift (h : i ≠ j) (P : FlagPair R (merge i j)) (Q : FlagPair P.pair.zeroLevi (order i j))
    (S : FlagPair R completeLabel) : WeylLift S.pair (P.pair.refinement Q.pair) :=
  WeylLift.ofSplit 1 (by
    rw [← refined_split h P Q S]
    ext X
    simp [Submodule.mem_map,R.ad_one])

theorem refineLift_apply (X : (P.pair.refinement Q.pair).splitPart) :
    ((refineLift h P Q S).split X).val = X.val := by
  rw [WeylLift.split_eq_ad,show (refineLift h P Q S).rep = 1 by rfl,inv_one,R.ad_one]

theorem outer_weight (a b : Fin n) :
    (refineLift h P Q S).split.dualMap (S.entryWeight a b)
      (P.pair.refinementSplitEquiv Q.pair (0,P.pair.regularElement)) =
    (merge i j b : ℝ) - merge i j a := by
  change S.entryWeight a b ((refineLift h P Q S).split _) = _
  rw [S.entryWeight_apply,refineLift_apply,P.pair.coe_refinementSplitEquiv]
  change RCLike.re (((0 : Matrix (Fin n) (Fin n) K) + P.pair.regular) a a - (0 + P.pair.regular) b b) = _
  rw [zero_add,P.regular,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  simp only [RCLike.algebraMap_eq_ofReal,map_sub,RCLike.ofReal_re]
  abel

theorem inner_weight (a b : Fin n) :
    (refineLift h P Q S).split.dualMap (S.entryWeight a b)
      (P.pair.refinementSplitEquiv Q.pair (Q.pair.regularElement,0)) =
    (order i j b : ℝ) - order i j a := by
  change S.entryWeight a b ((refineLift h P Q S).split _) = _
  rw [S.entryWeight_apply,refineLift_apply,P.pair.coe_refinementSplitEquiv]
  change RCLike.re ((Q.pair.regular + 0) a a - (Q.pair.regular + 0) b b) = _
  rw [add_zero,Q.regular,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  simp only [RCLike.algebraMap_eq_ofReal,map_sub,RCLike.ofReal_re]
  abel

theorem refineLift_positive (hd : R.dagger = AlgebraInvolution.ofStar) (hij : i.val + 1 = j.val)
    (α : Dual ℝ S.pair.splitPart) (hα : S.pair.IsRoot α) :
    0 < α ((refineLift h P Q S).split (P.pair.refinement Q.pair).regularElement) ↔
      0 < α S.pair.regularElement := by
  obtain ⟨a,b,_,rfl⟩ := S.root_eq_entryWeight hd hα
  let w := refineLift h P Q S
  have hr : (P.pair.refinement Q.pair).IsRoot (w.split.dualMap (S.entryWeight a b)) :=
    w.inverseLift.isRoot_split hα
  change 0 < (refineLift h P Q S).split.dualMap (S.entryWeight a b) _ ↔ _
  rw [P.pair.pos_regularElement_refinement_iff Q.pair hr.2,outer_weight,inner_weight,
    S.entryWeight_regular,sub_pos,sub_eq_zero,sub_pos,sub_pos,Int.cast_lt,Int.cast_lt,Int.cast_lt,
    Int.cast_inj,completeLabel_strictMono.lt_iff_lt,merged_lt h hij a b,eq_comm (a := merge i j b)]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2
