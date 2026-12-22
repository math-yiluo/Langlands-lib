import Langlands.Endoscopy.Classical.OddOrthogonalDynamicModel
import Langlands.Endoscopy.Classical.SplitBCSeparatingPoints
import Langlands.Endoscopy.CoTempered.StandardFlagModels

/-! # Rational parabolics for split odd special orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1400000
open AlgebraicGeometry
open scoped Classical Langlands.PadicField.CanonicalLocalField

namespace Langlands.Endoscopy.SplitBC.OddOrthogonal
open GroupScheme EvenOrthogonal.Cuts CoTempered
open scoped PadicPoints
universe u
attribute [local instance] padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (n : ℕ)
local notation "𝕂" => K.Carrier
local notation "G" => points Family.oddSO n 𝕂

/-- The single-subspace stabilizers as standard parabolics, indexed by dimension minus one. -/
def standardFlags : (realization K n).StandardFlags 𝕂 (Fin n) where
  P i := (standardParabolic (b := .oddSO) K (single i)).P
  L := singleLevi K .oddSO
  model := dynamicModel K
  weight i := labelWeight 𝕂 (cutLabel .oddSO (single i))
  factor _ := rfl
  contains i := flag_standard 𝕂 (single i)
  separate := single_separate K .oddSO
  bound := by
    refine (realization K n).root_card_le_rank.trans ?_
    change splitTorusRank (splitTorus.commGroupScheme (Spec (CommRingCat.of 𝕂))
      (ULift.{u} (Fin n))) ≤ _
    rw [splitTorusRank_splitTorus, Nat.card_ulift, Nat.card_eq_fintype_card]

/-- Rational parabolics with maximal proper members in matrix Levi coordinates. -/
def parabolics : ClassicalParabolics 𝕂 G := (standardFlags K n).coatomModels.system

/-- The rational realization of the split odd orthogonal parabolic system. -/
def rationalParabolics : (parabolics K n).RationalRealization 𝕂 :=
  (standardFlags K n).coatomModels.realization

end Langlands.Endoscopy.SplitBC.OddOrthogonal
