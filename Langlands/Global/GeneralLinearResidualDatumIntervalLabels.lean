import Langlands.Global.GeneralLinearResidualDatumWeightedPlane
import Langlands.Global.GeneralLinearResidualIntervalPoleEntry

/-! # Cuspidal labels of joined intervals -/
noncomputable section
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation NumberField
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

variable {n r : ℕ} {m d : Fin (n + 1) → ℕ}

theorem intervalJoinSlotEquiv_label {α : Type*} (L : Fin (n + 1) → α)
    (t : Fin (n + 1)) (h : Fin n) (heq : L t = L (t.succAbove h)) (p : Σ i, Fin (m i)) :
    L (t.succAbove (intervalJoinSlotEquiv m t h p).1) = L p.1 := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (intervalJoinSlotEquiv m t h).symm.surjective p
  rw [Equiv.apply_symm_apply]
  change L (t.succAbove i) = L (intervalJoinOldSlot m t h ⟨i,j⟩).1
  by_cases hi : i = h
  · subst i
    have he : m t + m (t.succAbove h) = intervalJoinLengths m t h h := by simp [intervalJoinLengths]
    obtain ⟨l, rfl⟩ := (finCongr he).surjective j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> rw [finCongr_apply] <;>
      simp [intervalJoinOldSlot, heq]
  · simp [intervalJoinOldSlot, hi]

namespace HeightIntervalChart
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {D : Fin r → ℕ}
    (S : ∀ i, CuspidalOperatorRealization F (D i)) (A : HeightIntervalChart r)

/-- Each interval carries one cuspidal class, of the prescribed rank, shared by all its slots. -/
def HasDatumLabels (L : Fin A.k → PositiveRankCuspidalClass F) : Prop :=
  (∀ j, A.d j = (L j).rankIndex + 1) ∧ ∀ i, L (A.slots i).1 = ⟨D i, (S i).isoClass⟩

theorem singleton_labels (hr : 0 < r) : (datumSingletonChart D hr).HasDatumLabels S
    (fun i => ⟨D i, (S i).isoClass⟩) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem matchesRanks_of_labels {L : Fin A.k → PositiveRankCuspidalClass F} (h : A.HasDatumLabels S L) :
    A.MatchesRanks D := by
  intro i
  rw [h.1, h.2]
  rfl

theorem commonDatumClass_of_labels {L : Fin A.k → PositiveRankCuspidalClass F}
    (h : A.HasDatumLabels S L) (hk : A.k = 1) : HasCommonDatumClass F S := by
  intro i j
  rw [← h.2 i, ← h.2 j]
  have he : (A.slots i).1 = (A.slots j).1 := by
    apply Fin.ext
    have hi := (A.slots i).1.isLt
    have hj := (A.slots j).1.isLt
    omega
  rw [he]

theorem joined_labels (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (slots : Fin r ≃ (Σ i, Fin (m i))) (t : Fin (n + 1)) (h : Fin n)
    {L : Fin (n + 1) → PositiveRankCuspidalClass F}
    (hL : (⟨n + 1, Nat.succ_pos _, m, d, hm, hd, slots⟩ : HeightIntervalChart r).HasDatumLabels S L)
    (heq : L t = L (t.succAbove h)) :
    (joinedHeightIntervalChart hm hd slots t h).HasDatumLabels S (L ∘ t.succAbove) := by
  refine ⟨fun i => hL.1 (t.succAbove i), fun i => ?_⟩
  exact (intervalJoinSlotEquiv_label L t h heq (slots i)).trans (hL.2 i)

theorem labelledPlane_zero_mem {L : Fin A.k → PositiveRankCuspidalClass F} (h : A.HasDatumLabels S L)
    {a : ℕ} {hd : ∑ i, (D i + 1) = a + 1} (C : DatumGramContour F a D hd)
    {f : (Fin r → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (i : Fin C.l) (τ : Equiv.Perm (Fin r)) {g : IntervalCentreEuclideanSpace A.m A.d → ℂ}
    (hm : AEStronglyMeasurable g volume) {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (hg : ∀ v, ‖g v‖ ≤ B * (1 + ‖v‖) ^ N) :
    A.planeEntry 0 τ (C.weightedPlaneKernel i A f 0 g) ∈ intervalGramSpan r (HasCommonDatumClass F S) :=
  C.weightedPlane_zero_mem hf hs i A (A.matchesRanks_of_labels S h)
    (A.commonDatumClass_of_labels S h) τ hm hB N hg

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
