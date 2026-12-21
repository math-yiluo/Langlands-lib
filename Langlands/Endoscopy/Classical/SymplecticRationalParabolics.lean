import Langlands.Endoscopy.Classical.SplitBCSeparatingPoints
import Langlands.Endoscopy.Classical.OddOrthogonalDynamicModel
import Langlands.Endoscopy.CoTempered.StandardFlagModels

/-! # Rational maximal parabolics of the split symplectic group -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField

namespace Langlands.Endoscopy.SplitBC.Symplectic
open GroupScheme SelfDualBlocks EvenOrthogonal.Cuts CoTempered
universe u

variable (F : Type u) [Field F] {n : ℕ}
local notation "R" => CommRingCat.of F

/-- The complete isotropic flag has labels `-n, ..., -1, 1, ..., n`. -/
def fullLabel (n : ℕ) (i : Index .sp n) : ℤ :=
  if i.val < n then (i.val : ℤ) - n else (i.val : ℤ) - n + 1

theorem fullLabel_selfDual : IsSelfDual (fullLabel n) := by
  intro i
  have hi := i.isLt
  have hr := Fin.val_rev i
  simp only [fullLabel, size] at hi hr ⊢
  split_ifs <;> omega

theorem fullLabel_strictMono : StrictMono (fullLabel n) := by
  intro i j h
  have hij : i.val < j.val := h
  unfold fullLabel
  split_ifs <;> omega

theorem generic_embedding :
    (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) ≫ embedding F n =
      GroupScheme.GeneralLinear.diagonalCocharacter (Fin (2*n)) R (-fullLabel n) := by
  have he : (chart F n).ν = labelWeight F (fullLabel n) := by
    change weights F n (fun i => (n : ℤ) - i.val) = weights F n (fun i => -fullLabel n (row .sp i))
    simp only [fullLabel, row, Fin.isLt, ite_true, neg_sub]
  rw [he]
  exact label_embedding F fullLabel_selfDual

theorem flag_standard (c : EvenOrthogonal.Cuts n) :
    Dynamic.parabolic (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) ≤
      Dynamic.parabolic (flagHom F c) := by
  have he := label_embedding F (cutLabel_isSelfDual (b := .sp) c)
  change flagHom F c ≫ embedding F n = _ at he
  erw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup
      (CommGroupScheme.groupHom (chart F n).ν ≫ (chart F n).i) (embedding F n) (closed F n),
    Dynamic.parabolic_eq_comap_of_isClosedSubgroup (flagHom F c) (embedding F n) (closed F n),
    generic_embedding, he]
  apply SubgroupFunctor.comap_mono
  apply diagonal_parabolic_le
  intro i j h
  have hb := cutLabel_monotone (b := .sp) c
  exact neg_lt_neg (fullLabel_strictMono
    (lt_of_not_ge fun hle => (not_lt_of_ge (hb hle)) (neg_lt_neg_iff.mp h)))

theorem chart_rank : splitTorusRank (chart F n).T = n := by
  change splitTorusRank (splitTorus.commGroupScheme (Spec R) (ULift.{u} (Fin n))) = n
  rw [splitTorusRank_splitTorus]
  simp [Nat.card_eq_fintype_card]

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
local notation "𝕂" => K.Carrier

def dynamicModel (i : Fin n) : (singleLevi K .sp i).DynamicModel (realization K n) where
  χ := flagHom 𝕂 (single i)
  pointP y := (flag_membership K (single i) y).1
  pointM y := (flag_membership K (single i) y).2.1
  pointU y := (flag_membership K (single i) y).2.2
  scalar m t h := by
    rw [singleLevi_eval K i m t h]
    rfl


/-- One standard maximal type for each nonzero isotropic dimension. -/
def standardFlags (n : ℕ) : (realization K n).StandardFlags 𝕂 (Fin n) where
  P i := (standardParabolic (b := .sp) K (single i)).P
  L := singleLevi K .sp
  model := dynamicModel K
  weight i := labelWeight 𝕂 (cutLabel .sp (single i))
  factor _ := rfl
  contains i := flag_standard 𝕂 (single i)
  separate := single_separate K .sp
  bound := (realization K n).root_card_le_rank.trans (by
    change splitTorusRank (chart 𝕂 n).T ≤ Fintype.card (Fin n)
    rw [chart_rank, Fintype.card_fin])

/-- Rational parabolic point images with classical product coordinates at maximal members. -/
def parabolics (n : ℕ) : ClassicalParabolics 𝕂 (points .sp n 𝕂) :=
  (standardFlags K n).coatomModels.system

def rationalParabolics (n : ℕ) : (parabolics K n).RationalRealization 𝕂 :=
  (standardFlags K n).coatomModels.realization

end Langlands.Endoscopy.SplitBC.Symplectic
