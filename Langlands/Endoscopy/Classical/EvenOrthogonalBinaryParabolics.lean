import Langlands.Endoscopy.Classical.EvenOrthogonalSeparatingPoints
import Langlands.Endoscopy.Classical.SplitBCRationalComparison

/-! # Rational parabolics and normalized comparison for nonsplit even special orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open Comparison Cuts CoTempered GroupScheme OuterDiagonal Separation Aubert.General
open scoped PadicPoints
universe u v
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m : ℕ} {d : K.Carrierˣ}
local notation "𝕂" => K.Carrier
local notation "G" => points m d

theorem flag_mem_iff (s : StandardFlag m d) (g : special m d) :
    specialEquiv m d g ∈ (standardParabolic K s).P ↔
      (∀ k ∈ s.cuts.ends, g.val ∈ (form m d).siegelParabolic (flag m 𝕂 k)) ∧
      ∀ w ∈ s.wing, g.val ∈ (form m d).siegelParabolic (completion m w.val) := by
  rw [standardParabolic_P, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    Subgroup.mem_subgroupOf]
  simp only [StandardFlag.connectedP, Subgroup.mem_inf, Subgroup.mem_iInf, g.property, true_and]
  constructor
  · intro h
    exact ⟨fun k hk => h _ (.inl ⟨k,hk,rfl⟩), fun w hw => h _ (.inr ⟨w,hw,rfl⟩)⟩
  · rintro ⟨h,h'⟩ _ (⟨k,hk,rfl⟩ | ⟨w,hw,rfl⟩)
    · exact h k hk
    · exact h' w hw

theorem common_mem_iff (i : Fin m) (g : special m d) :
    specialEquiv m d g ∈ (standardParabolic K (commonFlag d i)).P ↔
      g.val ∈ (form m d).siegelParabolic (flag m 𝕂 (i.val+1)) := by
  simp [flag_mem_iff, commonFlag, single]

theorem terminal_mem_iff (z : {z : 𝕂 // z ^ 2 = d.val}) (g : special m d) :
    specialEquiv m d g ∈ (standardParabolic K (terminalFlag m z)).P ↔
      g.val ∈ (form m d).siegelParabolic (completion m z.val) := by
  simp [flag_mem_iff, terminalFlag, emptyCuts]

namespace Binary
variable (m d) (hd : ¬ IsSquare d.val)

/-- All positive common dimensions, with the binary plane left in the middle. -/
def standardFlags : (binaryRealization m K d hd).StandardFlags 𝕂 (Fin m) where
  P i := (standardParabolic K (commonFlag d i)).P
  L := commonLevi K d
  model := commonModel K (Frame.binary m d) (rank_le_binary m d hd)
  weight i := weight (SplitBC.size .sp (m+1)) m 𝕂 (-flagLabel (commonFlag d i))
    (Frame.binary m d).room
  factor _ := rfl
  contains i := binary_standard K (commonFlag d i)
  separate i := by
    refine ⟨specialEquiv m d (commonPoint d i), fun j => ?_⟩
    rw [common_mem_iff, commonPoint_mem d i _ j.isLt]
    simp [Fin.ext_iff, ne_comm]
  bound := by
    refine (binaryRealization m K d hd).root_card_le_rank.trans ?_
    change splitTorusRank (splitTorus.commGroupScheme (Spec (CommRingCat.of 𝕂))
      (ULift.{u} (Fin m))) ≤ _
    rw [splitTorusRank_splitTorus, Nat.card_ulift, Nat.card_eq_fintype_card]

def parabolics : ClassicalParabolics 𝕂 G := (standardFlags K m d hd).coatomModels.system

def rationalParabolics : (parabolics K m d hd).RationalRealization 𝕂 :=
  (standardFlags K m d hd).coatomModels.realization

def normalizedComparison : (rationalParabolics K m d hd).NormalizedComparison.{u,v} :=
  (rationalParabolics K m d hd).normalizedComparison

def commonData (i : Fin m) : (commonLevi K d i).RationalData (binaryRealization m K d hd) :=
  (standardFlags K m d hd).rationalData i

def commonComparison (i : Fin m) : (commonData K m d hd i).Normalized.{u,v} :=
  (commonData K m d hd i).normalized

theorem stabilizer_eq (c : Cuts m) :
    (standardFlags K m d hd).stabilizer c.indices =
      (standardParabolic K (⟨c, none⟩ : StandardFlag m d)).P := by
  ext x
  obtain ⟨g,rfl⟩ := (specialEquiv m d).surjective x
  rw [CoTempered.RationalRealization.StandardFlags.mem_stabilizer, flag_mem_iff, forall_ends_iff]
  change (∀ i ∈ c.indices, specialEquiv m d g ∈ (standardParabolic K (commonFlag d i)).P) ↔ _
  simp [common_mem_iff]

theorem parabolic_iff (P : Subgroup G) :
    P ∈ (parabolics K m d hd).parabolic ↔ ∃ (c : Cuts m) (g : G),
      P = conjugateSubgroup g (standardParabolic K (⟨c, none⟩ : StandardFlag m d)).P := by
  refine ((standardFlags K m d hd).parabolic_iff P).trans ?_
  constructor
  · rintro ⟨s, g, rfl⟩
    exact ⟨ofIndices s, g, by rw [← stabilizer_eq K m d hd, indices_ofIndices]⟩
  · rintro ⟨c, g, rfl⟩
    exact ⟨c.indices, g, by rw [stabilizer_eq]⟩

theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ (parabolics K m d hd).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (i : Fin m) (g : G), P = conjugateSubgroup g (standardParabolic K (commonFlag d i)).P :=
  (standardFlags K m d hd).maximal_iff P

end Binary
end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
