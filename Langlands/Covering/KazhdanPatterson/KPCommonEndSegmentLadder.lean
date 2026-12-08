import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPSegmentExtremalTruncation
import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation

/-! # Nested segments with a common final coordinate -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
private abbrev SegmentOrdering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "Ordering" => (SegmentOrdering (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))

namespace KPCuspidalSegment

/-- The segment `[b-i,b]` on the cuspidal line of `Δ`. -/
def endingAt (Δ : Seg) (b : ℤ) (i : ℕ) : Seg :=
  Δ.interval (b - i) (i + 1) (Nat.succ_pos i)

theorem endingAt_memberWeakClass (Δ : Seg) (b : ℤ) (i j : ℕ) :
    (Δ.endingAt b i).memberWeakClass j = Δ.weakClassAt (b - i + j) := by
  rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt]
  rfl

/-- The class of the final member is independent of the length. -/
theorem endingAt_last_memberWeakClass (Δ : Seg) (b : ℤ) (i : ℕ) :
    (Δ.endingAt b i).memberWeakClass i = Δ.weakClassAt b := by
  rw [endingAt_memberWeakClass, sub_add_cancel]

/-- The nonempty prefix after deleting the final member of `[b-(i+1),b]` is
the segment `[b-(i+1),b-1]`. -/
theorem endingAt_initial (Δ : Seg) (b : ℤ) (i : ℕ) :
    (Δ.endingAt b (i + 1)).initial (i + 1) (Nat.succ_pos i) = Δ.endingAt (b - 1) i := by
  unfold endingAt
  have hStart : b - ((i + 1 : ℕ) : ℤ) = b - 1 - (i : ℤ) := by omega
  rw [hStart]
  rfl

/-- The nested segments `[b,b]`, `[b-1,b]`, …, `[b-k+1,b]` on one line. -/
def commonEndLadder (Δ : Seg) (b : ℤ) (k : ℕ) :
    Ordering (∑ i : Fin k, (Δ.endingAt b i).val.degree) where
  length := k
  segments i := Δ.endingAt b i
  degree_sum := rfl

variable [NeZero n]

/-- Segments on an aligned cuspidal line with the same final coordinate are weakly unlinked. -/
theorem not_isWeaklyLinked_of_common_end
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) {Δ Γ : Seg}
    (hClass : ∀ x : ℤ, Δ.weakClassAt x = Γ.weakClassAt x)
    (hEnd : Δ.val.start + Δ.val.length = Γ.val.start + Γ.val.length) :
    ¬ Δ.IsWeaklyLinked Γ := by
  intro hLink
  obtain ⟨k, hk, _, _, hNot₁, hNot₂⟩ :=
    (Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mp hLink
  have hkZero : k = 0 := by
    have h := Δ.weakClassAt_injective ((hClass 0).trans (hk 0))
    omega
  subst k
  rcases le_total Δ.val.start Γ.val.start with hStart | hStart
  · exact hNot₁ ⟨by omega, by omega⟩
  · exact hNot₂ ⟨by omega, by omega⟩

theorem commonEndLadder_isPairwiseWeaklyUnlinked
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (Δ : Seg) (b : ℤ) (k : ℕ) :
    (Δ.commonEndLadder b k).IsPairwiseWeaklyUnlinked := by
  intro i j _
  apply not_isWeaklyLinked_of_common_end hUnique
  · intro x
    rfl
  · change b - (i.val : ℤ) + ((i.val + 1 : ℕ) : ℤ) =
      b - (j.val : ℤ) + ((j.val + 1 : ℕ) : ℤ)
    omega

theorem commonEndLadder_initialWeakClass_injective (Δ : Seg) (b : ℤ) (k : ℕ) :
    Function.Injective (fun i => ((Δ.commonEndLadder b k).segments i).memberWeakClass 0) := by
  intro i j h
  change (Δ.endingAt b i).memberWeakClass 0 = (Δ.endingAt b j).memberWeakClass 0 at h
  rw [endingAt_memberWeakClass, endingAt_memberWeakClass] at h
  have hCoord := Δ.weakClassAt_injective h
  exact Fin.ext (by omega)

end KPCuspidalSegment

end Langlands.KazhdanPatterson
