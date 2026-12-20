import Langlands.Endoscopy.CoTempered.MixedPoints
import Langlands.Representation.Classification.MoeglinWaldspurgerAubertCorrectnessProof

/-! # Highest left derivatives in the presence of doubled point segments -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger Langlands.MoeglinWaldspurger.Derivation
open Langlands.Classification Langlands.Classification.LeftCuspidalDerivative

universe u v

namespace MixedPoints

/-- The least ending in a nonempty multisegment is unblocked. Thus vanishing of
all unmatched multisets below a bound forces the same bound on every ending. -/
theorem ending_ge_of_unmatched_eq_zero {a : Multisegment} {d : ℤ}
    (h : ∀ y : ℤ, y < d → unmatched a y = 0) : ∀ I ∈ a, d ≤ I.ending := by
  intro I hI
  obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image a.toFinset Interval.ending
    ⟨I, Multiset.mem_toFinset.mpr hI⟩
  apply le_trans _ (hmin I (Multiset.mem_toFinset.mpr hI))
  by_contra! hlt
  have hu : Unblocked a J.ending := by
    intro _ _ _ K hK he
    have := hmin K (Multiset.mem_toFinset.mpr hK)
    omega
  have hm : J ∈ unmatched a J.ending := by
    rw [unmatched_of_unblocked _ _ hu]
    exact Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp hJ, rfl⟩
  rw [h _ hlt] at hm
  exact Multiset.notMem_zero _ hm

private theorem doubled_ending (c : ℤ) (r : ℕ) : ∀ I ∈ doubled c r, c ≤ I.ending := by
  induction r generalizing c with
  | zero => simp [doubled]
  | succ r ih =>
    intro I hI
    rw [doubled, Multiset.mem_add] at hI
    rcases hI with hI | hI
    · have : I = point c := by simpa using hI
      subst I
      exact le_rfl
    · exact le_trans (by omega : c ≤ c + 1) (ih _ I hI)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ)

/-- The unmatched occurrences compute the highest left derivative of any head class. -/
theorem highest (a : Multisegment) (y : ℤ) :
    Highest.{u,v} F T ρ x a y (unmatched a y).card (leftDerivative a y) := by
  intro n m π σ hπ hσ
  have hD := derivativeFacts_LDrel.{u,v} leftCuspidalDerivativeLemma
    langlandsSubrepresentationRealization F T ρ x
  exact headData_of_twoEnd hD topUnmatchedCompatibility
    (fun b _ => labelClass_of_headClass hD topUnmatchedCompatibility chainUnmatchedCompatibility b)
    a y (Nat.lt_succ_self _) π σ hπ hσ

/-- Adding segments ending strictly above the coordinate preserves the order and
adds the same segments to the derivative. -/
theorem highest_add_of_lt_ending (a b : Multisegment) (y : ℤ)
    (hb : ∀ I ∈ b, y < I.ending) :
    Highest.{u,v} F T ρ x (a + b) y (unmatched a y).card (leftDerivative a y + b) := by
  have hf : b.filter (TwoEnd y) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro I hI
    have := hb I hI
    unfold TwoEnd
    omega
  have hu : unmatched (a + b) y = unmatched a y := by
    rw [← unmatched_filter, Multiset.filter_add, hf, add_zero, unmatched_filter]
  have hd : leftDerivative (a + b) y = leftDerivative a y + b := by
    unfold leftDerivative
    rw [hu, ← tsub_add_eq_add_tsub (unmatched_le a y), add_right_comm]
  rw [← hu, ← hd]
  intro n m π σ
  exact highest.{u,v} F T ρ x (a + b) y π σ

private theorem highest_pair (b : Multisegment) (y : ℤ) (hb : ∀ I ∈ b, y < I.ending) :
    Highest.{u,v} F T ρ x ({point y, point y} + b) y 2 b := by
  let pair : Multisegment := {point y, point y}
  have he : ∀ I ∈ pair, I.ending = y := by simp [pair, point]
  have hu : unmatched pair y = pair := by
    refine (unmatched_of_unblocked _ _ ?_).trans (Multiset.filter_eq_self.mpr he)
    intro _ _ _ J hJ h
    have := he J hJ
    omega
  intro n m π σ
  have h := highest_add_of_lt_ending.{u,v} F T ρ x pair b y hb π σ
  rw [leftDerivative, hu, tsub_self, zero_add] at h
  simpa [pair, shorten, Interval.dropLast, point] using h

end MixedPoints
open MixedPoints

/-- The two highest derivative calculations for a multisegment with doubled translates. -/
theorem mixedPoints : MixedPointsStatement.{u,v} := by
  intro p hp F T ρ x a c r
  constructor
  · intro y hy
    apply highest_add_of_lt_ending
    exact fun I hI => lt_of_lt_of_le hy (doubled_ending c r I hI)
  · intro l hl hzero
    have ha := ending_ge_of_unmatched_eq_zero hzero
    refine ⟨ha, ?_⟩
    intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r - j ≠ 0 by omega)
    rw [hk, Nat.succ_sub_one, doubled, add_left_comm]
    apply highest_pair
    intro I hI
    rcases Multiset.mem_add.mp hI with hI | hI
    · have := ha I hI
      omega
    · have := doubled_ending (c + j + 1) k I hI
      omega

end Langlands.Endoscopy.CoTempered
