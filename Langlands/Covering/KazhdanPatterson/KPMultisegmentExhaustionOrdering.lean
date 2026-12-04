import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumeration

/-! # The extremal enumeration step for genuine multisegment exhaustion -/

namespace Langlands.KazhdanPatterson

open Langlands.Combinatorics
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))

/-- Sum of the squares of the segment degrees, counting every occurrence. -/
def kpSegmentDegreeSquareSum (l : List Seg) : ℕ :=
  (l.map fun Δ => Δ.val.degree ^ 2).sum

private theorem degreeSquareSum_le (l : List Seg) :
    kpSegmentDegreeSquareSum l ≤ (l.map fun Δ => Δ.val.degree).sum ^ 2 := by
  induction l with
  | nil => simp [kpSegmentDegreeSquareSum]
  | cons Δ l ih =>
    simp only [kpSegmentDegreeSquareSum, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith [Nat.zero_le (Δ.val.degree * (l.map fun x => x.val.degree).sum)]

/-- Replacing a pair by its larger union and an intersection of complementary
degree increases the degree square sum. The second new degree can be zero. -/
theorem kp_degreeSquareSum_lt_of_union {a b union intersection : ℕ}
    (ha : a < union) (hb : b < union) (h : union + intersection = a + b) :
    a ^ 2 + b ^ 2 < union ^ 2 + intersection ^ 2 := by
  have ha' : 0 < (union : ℤ) - a := by omega
  have hb' : 0 < (union : ℤ) - b := by omega
  have hp := mul_pos ha' hb'
  zify at h ⊢
  have hI : (intersection : ℤ) = (a : ℤ) + b - union := by omega
  rw [hI]
  nlinarith only [hp]

set_option maxHeartbeats 600000 in
/-- For a collection of lists of fixed total degree, choose a list maximizing
the sum of squared degrees and then minimizing the number of precedence pairs.
This yields an allowed list if unrelated adjacent swaps preserve the collection
and a preceding adjacent pair admits a swap or a replacement of larger weight. -/
theorem KPMultisegmentOrdering.exists_ordered_of_local_replacements
    {r : ℕ} (P : List Seg → Prop) (hP : ∃ l, P l)
    (hRank : ∀ l, P l → (l.map fun Δ => Δ.val.degree).sum = r)
    (key : Seg → ℝ)
    (hkey : ∀ a b, a.WeaklyPrecedes b → key a < key b)
    (hSwap : ∀ (s t : List Seg) (a b : Seg),
      ¬ a.WeaklyPrecedes b → ¬ b.WeaklyPrecedes a →
        P (s ++ a :: b :: t) → P (s ++ b :: a :: t))
    (hReplace : ∀ (s t : List Seg) (a b : Seg), a.WeaklyPrecedes b → P (s ++ a :: b :: t) →
      P (s ++ b :: a :: t) ∨ ∃ w : List Seg,
        P (s ++ w ++ t) ∧ kpSegmentDegreeSquareSum [a, b] < kpSegmentDegreeSquareSum w) :
    ∃ l, P l ∧ (KPMultisegmentOrdering.ofList l).IsPrecedenceOrdered := by
  classical
  let R : Seg → Seg → Prop := KPCuspidalSegment.WeaklyPrecedes
  let w (l : List Seg) := kpSegmentDegreeSquareSum l
  let cost (l : List Seg) := r ^ 2 - w l
  have hbound (l : List Seg) (hl : P l) : w l ≤ r ^ 2 := by
    rw [← hRank l hl]
    exact degreeSquareSum_le l
  have hcost : ∃ k : ℕ, ∃ l, P l ∧ cost l = k := by
    obtain ⟨l, hl⟩ := hP
    exact ⟨cost l, l, hl, rfl⟩
  let P₀ (l : List Seg) := P l ∧ cost l = Nat.find hcost
  have hP₀ : ∃ l, P₀ l := Nat.find_spec hcost
  have hinv : ∃ k : ℕ, ∃ l, P₀ l ∧ relationInversions R l = k := by
    obtain ⟨l, hl⟩ := hP₀
    exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl₀, hl⟩ := Nat.find_spec hinv
  let Q (m : List Seg) := P₀ m ∧ relationInversions R m = Nat.find hinv
  have hperm (s t : List Seg) (a b : Seg) : cost (s ++ a :: b :: t) = cost (s ++ b :: a :: t) := by
    have h := (List.Perm.swap b a t).append_left s
    exact congrArg (r ^ 2 - ·) ((h.map fun Δ : Seg => Δ.val.degree ^ 2).sum_eq)
  have hQ (s t : List Seg) (a b : Seg) (hab : ¬ R a b) (hba : ¬ R b a)
      (hm : Q (s ++ a :: b :: t)) : Q (s ++ b :: a :: t) :=
    ⟨⟨hSwap s t a b hab hba hm.1.1, (hperm s t a b).symm.trans hm.1.2⟩,
      (relationInversions_swap_unrelated R s t a b hab hba).trans hm.2⟩
  have hno (s t : List Seg) (a b : Seg) (hm : Q (s ++ a :: b :: t)) : ¬ R a b := by
    intro hab
    have hba : ¬ R b a := fun h => (hkey a b hab).not_gt (hkey b a h)
    rcases hReplace s t a b hab hm.1.1 with hsw | ⟨ls, hls, hgt⟩
    · have hlt := relationInversions_swap_related_lt R s t a b hab hba
      have hkeep : P₀ (s ++ b :: a :: t) := ⟨hsw, (hperm s t a b).symm.trans hm.1.2⟩
      have hmin := Nat.find_min' hinv ⟨s ++ b :: a :: t, hkeep, rfl⟩
      have hcount : relationInversions R (s ++ a :: b :: t) = Nat.find hinv := hm.2
      omega
    · have hweight : w (s ++ a :: b :: t) < w (s ++ ls ++ t) := by
        simp only [w, kpSegmentDegreeSquareSum, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at hgt ⊢
        omega
      have hbound' := hbound _ hls
      have hmin := Nat.find_min' hcost ⟨s ++ ls ++ t, hls, rfl⟩
      have hc : cost (s ++ a :: b :: t) = Nat.find hcost := hm.1.2
      dsimp only [cost] at hmin hc
      omega
  have hz : relationInversions R l = 0 :=
    relationInversions_eq_zero_of_closed key hkey Q hQ hno ⟨hl₀, hl⟩
  refine ⟨l, hl₀.1, ((KPMultisegmentOrdering.ofList l).isPrecedenceOrdered_iff_pairwise).mpr ?_⟩
  simpa only [KPMultisegmentOrdering.ofList, List.ofFn_get] using (relationInversions_eq_zero_iff R l).mp hz

end Langlands.KazhdanPatterson
