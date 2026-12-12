import Langlands.Representation.RealReductive.Vogan.BlockRealCohomologicalDegree

/-! # The degree change for merging two paired block flags -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

private abbrev PairedIndex (p q : ℕ) := Fin (2 * (p + q))

/-- In the order of the flag the four block lengths are `p, q, q, p`. -/
def refinedPairedGrade (p q : ℕ) (i : PairedIndex p q) : ℤ :=
  if i.val < p then 2 else if i.val < p + q then 1 else if i.val < p + q + q then -1 else -2

/-- Merge the first two blocks and merge their two conjugate blocks. -/
def mergedPairedGrade (p q : ℕ) (i : PairedIndex p q) : ℤ :=
  if i.val < p + q then 1 else -1

private theorem refinedPairedGrade_rev (p q : ℕ) (i : PairedIndex p q) :
    refinedPairedGrade p q i.rev = -refinedPairedGrade p q i := by
  have hi := i.isLt
  simp only [refinedPairedGrade, Fin.val_rev]
  split_ifs <;> omega

private theorem mergedPairedGrade_rev (p q : ℕ) (i : PairedIndex p q) :
    mergedPairedGrade p q i.rev = -mergedPairedGrade p q i := by
  have hi := i.isLt
  simp only [mergedPairedGrade, Fin.val_rev]
  split_ifs <;> omega

private def refinedCoordinate (p q : ℕ) (x : PairedIndex p q × PairedIndex p q) : Prop :=
  refinedPairedGrade p q x.2 < refinedPairedGrade p q x.1 ∧ x.1 < x.2.rev

private def mergedCoordinate (p q : ℕ) (x : PairedIndex p q × PairedIndex p q) : Prop :=
  mergedPairedGrade p q x.2 < mergedPairedGrade p q x.1 ∧ x.1 < x.2.rev

private def removedCoordinate (p q : ℕ) (x : PairedIndex p q × PairedIndex p q) : Prop :=
  x.1.val < p ∧ p ≤ x.2.val ∧ x.2.val < p + q

private theorem refinedCoordinate_iff (p q : ℕ) (x : PairedIndex p q × PairedIndex p q) :
    refinedCoordinate p q x ↔ mergedCoordinate p q x ∨ removedCoordinate p q x := by
  obtain ⟨i, j⟩ := x
  have hi := i.isLt
  have hj := j.isLt
  simp only [refinedCoordinate, mergedCoordinate, removedCoordinate, refinedPairedGrade,
    mergedPairedGrade, Fin.lt_def, Fin.val_rev]
  split_ifs <;> omega

private theorem mergedCoordinate_disjoint (p q : ℕ) :
    Disjoint (mergedCoordinate p q) (removedCoordinate p q) := by
  apply disjoint_iff_inf_le.mpr
  rintro ⟨i, j⟩ ⟨hMerged, hRemoved⟩
  change False
  change i.val < p ∧ p ≤ j.val ∧ j.val < p + q at hRemoved
  have hi : i.val < p + q := by omega
  simp [mergedCoordinate, mergedPairedGrade, hi, hRemoved.2.2] at hMerged

private def removedCoordinateEquiv (p q : ℕ) : Subtype (removedCoordinate p q) ≃ Fin p × Fin q where
  toFun x := ⟨⟨x.1.1.val, x.2.1⟩, ⟨x.1.2.val - p, by
    obtain ⟨hlo, hhi⟩ := x.2.2
    omega⟩⟩
  invFun x :=
    ⟨(⟨x.1.val, by have h := x.1.isLt; omega⟩, ⟨p + x.2.val, by have h := x.2.isLt; omega⟩),
      x.1.isLt, by change p ≤ p + x.2.val; omega,
        by change p + x.2.val < p + q; have h := x.2.isLt; omega⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl (Fin.ext ?_)
    have h := x.2.2.1
    change p + (x.1.2.val - p) = x.1.2.val
    omega
  right_inv x := by
    refine Prod.ext rfl (Fin.ext ?_)
    change (p + x.2.val) - p = x.2.val
    omega

private theorem pairedGrade_card (p q : ℕ) :
    Fintype.card (BlockCompactCoordinateIndex Fin.revPerm (refinedPairedGrade p q)) =
      Fintype.card (BlockCompactCoordinateIndex Fin.revPerm (mergedPairedGrade p q)) + p * q := by
  classical
  let f := (Equiv.subtypeEquivProp (funext fun x => propext (refinedCoordinate_iff p q x))).trans
    (subtypeOrEquiv _ _ (mergedCoordinate_disjoint p q))
  let f' : BlockCompactCoordinateIndex Fin.revPerm (refinedPairedGrade p q) ≃
      BlockCompactCoordinateIndex Fin.revPerm (mergedPairedGrade p q) ⊕ (Fin p × Fin q) :=
    f.trans (Equiv.sumCongr (Equiv.refl _) (removedCoordinateEquiv p q))
  exact (Fintype.card_congr f').trans (by simp)

/-- For the paired four-block flag with sizes `p, q, q, p`, merging the
two positive blocks and the two negative blocks removes `p*q` from the
dimension of the compact nilradical. -/
def BlockRealMergedDegreeStatement : Prop :=
  ∀ (p q : ℕ),
    ∃ (Q₀ Q : VoganThetaParabolic (glReal (2 * (p + q)))),
      (∀ X, X ∈ Q₀.lie ↔
        (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive X).BlockTriangular
          (OrderDual.toDual ∘ refinedPairedGrade p q)) ∧
      (∀ X, X ∈ Q.lie ↔
        (glRealPairedLieMatrix Fin.revPerm Fin.rev_involutive X).BlockTriangular
          (OrderDual.toDual ∘ mergedPairedGrade p q)) ∧
      Q₀.degree = Q.degree + p * q

theorem blockRealMergedDegree : BlockRealMergedDegreeStatement := by
  intro p q
  obtain ⟨Q₀, h₀, hp₀⟩ := blockRealThetaParabolic _ Fin.revPerm Fin.rev_involutive
    (refinedPairedGrade p q) (refinedPairedGrade_rev p q)
  obtain ⟨Q, h, hp⟩ := blockRealThetaParabolic _ Fin.revPerm Fin.rev_involutive
    (mergedPairedGrade p q) (mergedPairedGrade_rev p q)
  refine ⟨Q₀, Q, h₀, h, ?_⟩
  rw [blockRealCohomologicalDegree _ Fin.revPerm Fin.rev_involutive (refinedPairedGrade p q)
      (refinedPairedGrade_rev p q) Q₀ h₀ hp₀,
    blockRealCohomologicalDegree _ Fin.revPerm Fin.rev_involutive (mergedPairedGrade p q)
      (mergedPairedGrade_rev p q) Q h hp,
    pairedGrade_card]

#check BlockRealMergedDegreeStatement

end Langlands.RealReductive
