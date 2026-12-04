import Langlands.Automorphic.BlockShapeConstantTerm
import Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionStatement

/-! # Detection by cuspidal data from the induction on standard block parabolics

`GeneralLinearStandardBlockL2CuspidalityStatement` and
`GeneralLinearCuspidalDatumConstantTermStatement` imply
`GeneralLinearCuspidalDatumDetectionStatement`, by induction on the standard block parabolics
from the smallest one (the upper triangular Borel subgroup) upwards. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions

/-- Every ordered block shape is the shape `cuspidalDatumShape` of the block sizes minus one. -/
theorem cuspidalDatumShape_size_sub_one {n : ℕ} (B : GeneralLinear.BlockShape n)
    (h : ∑ j, (B.size j - 1 + 1) = n) :
    cuspidalDatumShape (fun j => B.size j - 1) h = B := by
  obtain ⟨k, s, hs, hsum⟩ := B
  simp only [cuspidalDatumShape, GeneralLinear.BlockShape.mk.injEq, heq_eq_eq, true_and]
  funext j
  exact Nat.sub_add_cancel (hs j)

/-- The block sizes minus one of an ordered block shape of `n` satisfy the size condition of
`cuspidalDatumShape`. -/
theorem sum_size_sub_one_add_one {n : ℕ} (B : GeneralLinear.BlockShape n) :
    ∑ j, (B.size j - 1 + 1) = n := by
  calc ∑ j, (B.size j - 1 + 1) = ∑ j, B.size j :=
        Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (B.positive j)
    _ = n := B.sum_eq

/-- For a shape with at most one block the standard weight is identically zero. -/
theorem standardBlockWeight_eq_zero_of_length_le_one {n : ℕ} (B : GeneralLinear.BlockShape n)
    (hB : B.length ≤ 1) (x : Fin n) : standardBlockWeight B.cuts x = 0 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  have hi : i.val = 0 := by omega
  have h := standardBlockWeight_on_index B i a
  rw [hi, Nat.cast_zero, neg_zero] at h
  exact h

/-- A proper rational parabolic subgroup of `GL_n` that is the block parabolic of an ordered
block shape forces the shape to have at least two blocks. -/
theorem one_lt_length_of_properRationalParabolic {F : Type} [Field F] {n : ℕ}
    (B : GeneralLinear.BlockShape n)
    (P : ProperRationalParabolic (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
    (hP : P.val.val = GroupScheme.GeneralLinear.blockParabolic (Fin n) (CommRingCat.of F)
      (standardBlockWeight B.cuts)) :
    1 < B.length := by
  by_contra hB
  apply P.property
  rw [hP]
  refine blockParabolic_eq_top_of_forall_le fun i j => ?_
  rw [standardBlockWeight_eq_zero_of_length_le_one B (not_lt.mp hB) i,
    standardBlockWeight_eq_zero_of_length_le_one B (not_lt.mp hB) j]

/-- **Detection by cuspidal data, from the induction step.**
`GeneralLinearStandardBlockL2CuspidalityStatement` and
`GeneralLinearCuspidalDatumConstantTermStatement` imply
`GeneralLinearCuspidalDatumDetectionStatement`. -/
theorem generalLinearCuspidalDatumDetection_of_constantTerm
    (hA : GeneralLinearStandardBlockL2CuspidalityStatement)
    (hB : GeneralLinearCuspidalDatumConstantTermStatement) :
    GeneralLinearCuspidalDatumDetectionStatement := by
  intro F _ _ _ r y hy
  refine hA F r y fun B => ?_
  suffices h : ∀ m (B : GeneralLinear.BlockShape (r + 1)), (B.cuts)ᶜ.card = m →
      HasVanishingStandardBlockL2ConstantTerm F r y B from h _ B rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro B hm P hP
    have hk : 1 < B.length := one_lt_length_of_properRationalParabolic B P hP
    have hshape := cuspidalDatumShape_size_sub_one B (sum_size_sub_one_add_one B)
    have hstep := hB F r y B.length (fun j => B.size j - 1) (sum_size_sub_one_add_one B)
      (fun B' hB' => by
        rw [hshape] at hB'
        refine ih _ ?_ B' rfl
        rw [← hm, Finset.card_compl, Finset.card_compl]
        have h₁ := Finset.card_lt_card hB'
        have h₂ := Finset.card_le_univ B'.cuts
        omega)
      (fun S hS v hv => hy B.length _ (sum_size_sub_one_add_one B) S hk hS v hv)
    rw [hshape] at hstep
    exact hstep P hP

end Langlands.Automorphic.DiscreteHeckeIsolation
