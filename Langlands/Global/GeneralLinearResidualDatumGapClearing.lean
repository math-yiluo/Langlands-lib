import Langlands.Global.GeneralLinearResidualDatumPairClearing
import Langlands.Global.GeneralLinearResidualDatumInversionEntries

/-! # Clearing products of one-variable factors in the ordered chamber -/
noncomputable section
open Langlands.GeneralLinear Langlands.Analysis
open scoped Classical
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*}
local notation "Z" => (Fin b → ℂ)

/-- A numerator for an initial function times a prescribed factor. Equality
is required only where all the ordered gaps have sufficiently large real part. -/
def AdmitsGapClearing (P f : Z → ℂ) : Prop :=
  ∃ R : Z → ℂ, (∀ s : Z, Antitone (fun i => (s i).re) → AnalyticAt ℂ R s) ∧
    (∀ T : ℝ, ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s : Z, Antitone (fun i => (s i).re) →
      (∀ i, |(s i).re| ≤ T) → ‖R s‖ ≤ A * (1 + ‖s‖) ^ N) ∧
    ∃ a : ℝ, ∀ s : Z, (∀ i j, i < j → a < (s i).re - (s j).re) → R s = P s * f s

namespace AdmitsGapClearing
variable {P Q f g : (Fin b → ℂ) → ℂ}

theorem const (c : ℂ) : AdmitsGapClearing (1 : Z → ℂ) (fun _ => c) := by
  refine ⟨fun _ => c, fun _ _ => analyticAt_const,
    fun _ => ⟨‖c‖, 0, norm_nonneg _, fun _ _ _ => by simp⟩, 0, fun _ _ => by simp⟩

theorem zero (P : Z → ℂ) : AdmitsGapClearing P 0 := by
  refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => ⟨0, 0, le_rfl,
    fun _ _ _ => by simp⟩, 0, fun _ _ => by simp⟩

theorem add (h : AdmitsGapClearing P f) (k : AdmitsGapClearing P g) :
    AdmitsGapClearing P (f + g) := by
  obtain ⟨R, ha, hb, a, he⟩ := h
  obtain ⟨S, hc, hd, c, hi⟩ := k
  refine ⟨R + S, fun s hs => (ha s hs).add (hc s hs), ?_, max a c, fun s hs => ?_⟩
  · intro T
    obtain ⟨A, m, hA, hR⟩ := hb T
    obtain ⟨B, n, hB, hS⟩ := hd T
    refine ⟨A + B, max m n, by positivity, fun s hs ht => ?_⟩
    have h1 := le_add_of_nonneg_right (a := (1 : ℝ)) (norm_nonneg s)
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hR s hs ht).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (le_max_left _ _)) hA))
      ((hS s hs ht).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (le_max_right _ _)) hB)))
  · rw [Pi.add_apply, Pi.add_apply, mul_add, he s (fun i j hij =>
      (le_max_left a c).trans_lt (hs i j hij)), hi s (fun i j hij =>
      (le_max_right a c).trans_lt (hs i j hij))]

theorem mul (h : AdmitsGapClearing P f) (k : AdmitsGapClearing Q g) :
    AdmitsGapClearing (P * Q) (f * g) := by
  obtain ⟨R, ha, hb, a, he⟩ := h
  obtain ⟨S, hc, hd, c, hi⟩ := k
  refine ⟨R * S, fun s hs => (ha s hs).mul (hc s hs), ?_, max a c, fun s hs => ?_⟩
  · intro T
    obtain ⟨A, m, hA, hR⟩ := hb T
    obtain ⟨B, n, hB, hS⟩ := hd T
    refine ⟨A * B, m + n, by positivity, fun s hs ht => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm A]
    exact mul_le_mul (hR s hs ht) (hS s hs ht) (norm_nonneg _) (by positivity)
  · simp only [Pi.mul_apply, he s (fun i j hij => (le_max_left a c).trans_lt (hs i j hij)),
      hi s (fun i j hij => (le_max_right a c).trans_lt (hs i j hij))]
    exact mul_mul_mul_comm _ _ _ _

theorem smul (h : AdmitsGapClearing P f) (c : ℂ) : AdmitsGapClearing P (c • f) := by
  have hc := (const (b := b) c).mul h
  rw [one_mul] at hc
  exact hc

theorem prod {ι : Type*} (J : Finset ι) (p q : ι → Z → ℂ)
    (h : ∀ i ∈ J, AdmitsGapClearing (p i) (q i)) :
    AdmitsGapClearing (∏ i ∈ J, p i) (∏ i ∈ J, q i) := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact const 1
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end AdmitsGapClearing

/-- The linear form for one ordered pair takes the chamber to the closed
right half-plane and bounded real parts to a bounded strip. -/
theorem HasPairClearing.gap {f : ℂ → ℂ} {cond : Prop} (h : HasPairClearing f cond)
    {i j : Fin b} (hij : i < j) :
    AdmitsGapClearing (fun s : Z => if cond then s i - s j - 1 else 1)
      (fun s => f (s i - s j)) := by
  obtain ⟨R, ha, hg, a, he⟩ := h
  have hre (s : Z) (hs : Antitone (fun k => (s k).re)) : 0 ≤ (s i - s j).re :=
    sub_nonneg.mpr (hs hij.le)
  refine ⟨fun s => R (s i - s j), fun s hs => ?_, ?_, a, fun s hs => he _ (hs i j hij)⟩
  · have hp (k : Fin b) : AnalyticAt ℂ (fun x : Z => x k) s :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin b => ℂ) k).analyticAt s
    exact AnalyticAt.comp (f := fun t : Z => t i - t j) (x := s) (ha _ (hre s hs)) ((hp i).sub (hp j))
  · intro T
    obtain ⟨A, n, hA, hR⟩ := hg (2 * T)
    refine ⟨A * 2 ^ n, n, by positivity, fun s hs ht => ?_⟩
    have hu : (s i - s j).re ≤ 2 * T := by
      rw [Complex.sub_re]
      linarith [(abs_le.mp (ht i)).2, (abs_le.mp (ht j)).1]
    refine (hR _ ⟨hre s hs, hu⟩).trans ?_
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hA
    apply pow_le_pow_left₀ (by positivity)
    linarith [Complex.abs_im_le_norm (s i - s j), norm_sub_le (s i) (s j),
      norm_le_pi_norm s i, norm_le_pi_norm s j]

/-- The initial product indexed by the inversions of `w` only needs the
factors from equal labels in its clearing. -/
theorem admitsGapClearing_inversions (L : Fin b → α) (w : Equiv.Perm (Fin b))
    (f : Fin b × Fin b → ℂ → ℂ) (h : ∀ p ∈ permutationInversions b w,
      HasPairClearing (f p) (L p.1 = L p.2)) :
    AdmitsGapClearing (coordinateDifferenceProduct (dominantInversions L w) 1)
      (fun s : Z => ∏ p ∈ permutationInversions b w, f p (s p.1 - s p.2)) := by
  let D := permutationInversions b w
  have he : dominantInversions L w = D.filter (fun p => L p.1 = L p.2) := by
    ext p
    rw [dominantInversions, Finset.mem_inter, mem_dominantPairs, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨((mem_permutationInversions_iff b w p).mp h.1).1, h.2⟩, h.1⟩⟩
  have hp := AdmitsGapClearing.prod D
    (fun p s => if L p.1 = L p.2 then s p.1 - s p.2 - 1 else 1)
    (fun p s => f p (s p.1 - s p.2))
    (fun p hp => (h p hp).gap ((mem_permutationInversions_iff b w p).mp hp).1)
  rw [he]
  convert hp using 1
  · funext s
    rw [Finset.prod_apply, coordinateDifferenceProduct, Finset.prod_filter]
  · funext s
    rw [Finset.prod_apply]

/-- Finite linear combinations of products indexed by a fixed permutation,
with the pole condition determined by the source labels. -/
def inversionProductSpan (L : Fin b → α) (w : Equiv.Perm (Fin b)) : Submodule ℂ (Z → ℂ) :=
  Submodule.span ℂ {g | ∃ f : Fin b × Fin b → ℂ → ℂ,
    (∀ p ∈ permutationInversions b w, HasPairClearing (f p) (L p.1 = L p.2)) ∧
    g = fun s => ∏ p ∈ permutationInversions b w, f p (s p.1 - s p.2)}

theorem admitsGapClearing_of_mem_inversionProductSpan {L : Fin b → α} {w : Equiv.Perm (Fin b)}
    {g : Z → ℂ} (h : g ∈ inversionProductSpan L w) :
    AdmitsGapClearing (coordinateDifferenceProduct (dominantInversions L w) 1) g := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨f, hf, rfl⟩ := hm
    exact admitsGapClearing_inversions L w f hf
  | zero => exact AdmitsGapClearing.zero _
  | add _ _ _ _ h k => exact h.add k
  | smul c _ _ h => exact h.smul c

end Langlands.Global.GeneralLinearResidual
