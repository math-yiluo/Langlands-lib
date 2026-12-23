import Langlands.Endoscopy.Classical.EvenOrthogonalBinaryParabolics
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagFactorization

/-! # The two terminal parabolics of the connected split even orthogonal group -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Split
open Comparison CoTempered GroupScheme Separation Aubert.General
open scoped PadicPoints
universe u v
variable {m : ℕ}

/-- There is one node for each dimension strictly below `m`, and two for `m+1`. -/
abbrev Node (m : ℕ) := Fin (m - 1) ⊕ Bool

def commonIndex (i : Fin (m - 1)) : Fin m := ⟨i.val, by omega⟩

theorem commonIndex_lt (i : Fin (m - 1)) : (commonIndex i).val + 1 < m := by
  change i.val + 1 < m
  omega

section Field
variable {F : Type u} [Field F] [CharZero F] {d : Fˣ} (z : {w : F // w ^ 2 = d.val})

/-- The two terminal nodes are indexed by the two roots of `d`. -/
def side : Bool ≃ {w : F // w ^ 2 = d.val} :=
  Equiv.ofBijective (fun b => if b then ⟨-z.val, by rw [neg_sq, z.property]⟩ else z) (by
    have h : z.val ≠ -z.val := CharZero.eq_neg_self_iff.not.mpr (wing_ne_zero z)
    constructor
    · intro a b
      cases a <;> cases b <;> simp [Subtype.ext_iff, h, h.symm]
    · intro w
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (w.property.trans z.property.symm) with hw | hw
      · exact ⟨false, Subtype.ext hw.symm⟩
      · exact ⟨true, Subtype.ext hw.symm⟩)

def nodeFlag : Node m → StandardFlag m d
  | .inl i => commonFlag d (commonIndex i)
  | .inr a => terminalFlag m (side z a)

end Field

attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {d : K.Carrierˣ}
    (hm : 0 < m) (z : {w : K.Carrier // w ^ 2 = d.val})
local notation "𝕂" => K.Carrier
local notation "G" => points m d

def nodeLevi (i : Node m) : ClassicalLevi 𝕂 (standardParabolic K (nodeFlag z i)).P := by
  cases i with
  | inl i => exact commonLevi K d (commonIndex i)
  | inr a => exact terminalLevi K m (side z a)

def nodeModel (i : Node m) : (nodeLevi K z i).DynamicModel (wingRealization m K d z) := by
  cases i with
  | inl i => exact commonModel K (Frame.wing m z) (rank_le_wing m d z) (commonIndex i)
  | inr a => exact terminalModel K (Frame.wing m z) (rank_le_wing m d z) (side z a)

theorem nodeModel_χ (i : Node m) : (nodeModel K z i).χ = flagHom (nodeFlag z i) := by
  cases i <;> rfl

include hm in
theorem separate (i : Node m) :
    ∃ g : G, ∀ j : Node m, g ∈ (standardParabolic K (nodeFlag z j)).P ↔ i ≠ j := by
  cases i with
  | inl i =>
    refine ⟨specialEquiv m d (commonPoint d (commonIndex i)), ?_⟩
    rintro (j | b)
    · rw [nodeFlag, common_mem_iff, commonPoint_mem d _ _ (commonIndex j).isLt]
      simp [commonIndex, Fin.ext_iff, ne_comm]
    · rw [nodeFlag, terminal_mem_iff]
      exact iff_of_true (commonPoint_completion d _ (commonIndex_lt i) (side z b).property) (by simp)
  | inr a =>
    refine ⟨specialEquiv m d (terminalPoint d hm (side z a)), ?_⟩
    rintro (j | b)
    · rw [nodeFlag, common_mem_iff]
      exact iff_of_true (terminalPoint_flag d hm _ _ (commonIndex_lt j)) (by simp)
    · rw [nodeFlag, terminal_mem_iff, terminalPoint_mem]
      simp

/-- A single fixed split torus supports both terminal cocharacters. -/
def standardFlags :
    (wingRealization m K d z).StandardFlags 𝕂 (Node m) where
  P i := (standardParabolic K (nodeFlag z i)).P
  L := nodeLevi K z
  model := nodeModel K z
  weight i := wingWeight z (nodeFlag z i)
  factor i := (nodeModel_χ K z i).trans (wingWeight_spec z (nodeFlag z i))
  contains i := by rw [nodeModel_χ]; exact wing_standard K z _
  separate := separate K hm z
  bound := by
    refine (wingRealization m K d z).root_card_le_rank.trans ?_
    change splitTorusRank (splitTorus.commGroupScheme (Spec (CommRingCat.of 𝕂))
      (ULift.{u} (Fin (m+1)))) ≤ _
    rw [splitTorusRank_splitTorus, Nat.card_ulift, Nat.card_eq_fintype_card]
    simp only [Node, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega

def parabolics : ClassicalParabolics 𝕂 G := (standardFlags K hm z).coatomModels.system

def rationalParabolics : (parabolics K hm z).RationalRealization 𝕂 :=
  (standardFlags K hm z).coatomModels.realization

def normalizedComparison : (rationalParabolics K hm z).NormalizedComparison.{u,v} :=
  (rationalParabolics K hm z).normalizedComparison

def nodeData (i : Node m) : (nodeLevi K z i).RationalData (wingRealization m K d z) :=
  (standardFlags K hm z).rationalData i

def nodeComparison (i : Node m) : (nodeData K hm z i).Normalized.{u,v} :=
  (nodeData K hm z i).normalized

theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ (parabolics K hm z).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (i : Node m) (g : G), P = conjugateSubgroup g (standardParabolic K (nodeFlag z i)).P :=
  (standardFlags K hm z).maximal_iff P

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Split
