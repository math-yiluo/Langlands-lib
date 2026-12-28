import Langlands.Stabilization.Geometric.Descent.StableInversion
import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # The actual proper rows of the ordinary elliptic comparison -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ}

/-- Every proper pair mapping to the part of `a`, restricted by the
 elliptic and admissibility conditions on the auxiliary side and by
 nonzero transfer. There is no condition on the lower coefficient. -/
def properRows (A : CoefficientCase.{0,0,0,0} F) (a : A.D.Γ) : Set (A.C.proper.Fibre a.1) :=
  {x | x.val.1 ∈ A.C.lowerEll ∧ (A.C.proper.aux x.val.1.1).basis.admissibleΔE x.val.1.2.val ∧
    A.D.transfer ⟨a.1, x.val.2⟩ a ≠ 0}

namespace ProperRow

variable (ha : A ∈ W.cases) (x : ↥(properRows A a))

abbrev aux := A.C.proper.aux x.val.val.1.1

abbrev transfer := A.D.transfer ⟨a.1, x.val.val.2⟩ a

/-- The admissible stable elliptic label in the smaller family selected
 by closure of the simultaneous system. -/
def label : StableLeviLabel.{0,0,0,0} F A.V where
  B := A.auxiliary x.val.val.1.1 ((W.lowerFamilies ha).C x.val.val.1.1)
  places := rfl
  quasi := (aux x).quasiSplit
  δ := x.val.val.1.2
  elliptic := ((W.lowerFamilies ha).uses _ _).1.mp x.property.1
  admissible := x.property.2.1

theorem label_mem : (label ha x).B ∈ W.cases := W.auxiliary_mem ha _

theorem lower : A.C.lower elliptic x.val.val.1 = (label ha x).coeff := by
  rw [((W.lowerFamilies ha).uses x.val.val.1.1 x.val.val.1.2).2.2, ite_eq_left x.property.2.1]
  rfl

/-- The auxiliary has lower induction rank, including the possible
 equal-dimensional quasi-split step. -/
theorem rank : inductionRank (label ha x).B.G < inductionRank A.G := by
  change inductionRank (aux x).H < inductionRank A.G
  have hs := (aux x).smaller (Classical.choice (aux x).H.nonempty) (Classical.choice A.G.nonempty)
  unfold inductionRank
  rcases hs with hs | ⟨he, hh, hg⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hh, ite_eq_right hg, he]
    omega

/-- The p. 15 hypothesis for the source supplies the p. 15 hypothesis
 for a proper auxiliary. Every case used at a quasi-split auxiliary
 has strictly smaller dimension than the original source. -/
theorem induction {I : Set (EllipticCase.{0,0,0,0} F)} (ih : InductionHypothesis A.G I) :
    InductionHypothesis (label ha x).B.G I := by
  intro e he hl
  apply ih e he
  left
  intro i j
  rcases hl with hl | hl
  · let k := Classical.choice (aux x).H.nonempty
    rcases (aux x).smaller k j with h | h
    · exact (hl i k).trans h
    · exact (hl i k).trans_eq h.1
  · exact (hl.1 (label ha x).quasi).elim

def term : ℂ := A.C.weight x.val * (label ha x).coeff * transfer x

theorem finite : (Function.support (term (a := a) ha)).Finite := by
  apply ((A.C.finite elliptic a.1).preimage
    (Subtype.val_injective (p := (· ∈ properRows A a))).injOn).subset
  intro y hy
  change A.C.lower elliptic y.val.val.1 ≠ 0
  rw [lower ha y]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hy)

include ha in
/-- Expression (6.1) in proper stable labels. Distinct preimages of a
 single ambient transfer index remain distinct. -/
theorem sum : properCoordinate A.C a = ∑ᶠ y : ↥(properRows A a), term ha y := by
  let f := fun y : A.C.proper.Fibre a.1 =>
    A.C.weight y * A.C.lower elliptic y.val.1 * A.D.transfer ⟨a.1, y.val.2⟩ a
  have hs : Function.support f ⊆ (A.C.lowerFibre elliptic a.1).support := by
    intro y hy
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hy))
  have ht : ∀ y ∈ Function.support f, y ∈ properRows A a ↔ y ∈ Set.univ := by
    intro y hy
    obtain ⟨he, hd⟩ := (W.lowerFamilies ha).elliptic.2 y.val.1
      (right_ne_zero_of_mul (left_ne_zero_of_mul hy))
    exact iff_of_true ⟨he, hd, right_ne_zero_of_mul hy⟩ (Set.mem_univ _)
  calc
    properCoordinate A.C a = ∑ᶠ y, f y := (finsum_eq_sum_of_support_subset f hs).symm
    _ = ∑ᶠ y : ↥(properRows A a), f y.val := by
      rw [finsum_set_coe_eq_finsum_mem (f := f) (properRows A a),
        finsum_mem_inter_support_eq' f _ _ ht, finsum_mem_univ]
    _ = _ := by
      apply finsum_congr
      intro y
      unfold term f
      rw [lower ha y]

end ProperRow
end Langlands.Stabilization.Geometric.Descent
