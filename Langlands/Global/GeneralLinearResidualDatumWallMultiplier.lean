import Langlands.Global.GeneralLinearResidualHigherSupport
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removing unit walls by finite height differences -/
noncomputable section
open Langlands.Analysis MeasureTheory NumberField Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} {L : Fin b → α}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "P" => (Fin b × Fin b)

/-- Symbol of a product of height differences in the first argument of the
pairing, before complex conjugation. -/
def wallMultiplier (J : Finset P) (t : P → ℝ) (z : Z) : ℂ :=
  ∏ p ∈ J, (Complex.exp (-((z p.1 - z p.2) * t p)) - Complex.exp (-(t p : ℂ)))

theorem exists_wallMultiplier_ne_zero {J : Finset P} {s : Fin b → ℂ}
    (h : ∀ p ∈ J, s p.1 - s p.2 ≠ 1) : ∃ t, wallMultiplier J t s ≠ 0 := by
  have hs (p : P) : ∃ t : ℝ, p ∈ J →
      Complex.exp (-((s p.1 - s p.2) * t)) ≠ Complex.exp (-(t : ℂ)) := by
    by_cases hp : p ∈ J
    · obtain ⟨v, hv⟩ := heightShiftCharacter_separates (s := fun _ : Fin 1 => s p.1 - s p.2)
        (z := fun _ => 1) (fun he => h p hp (congrFun he 0))
      exact ⟨v 0, fun _ => by simpa [heightShiftCharacter, Fintype.sum_unique] using hv⟩
    exact ⟨0, fun h' => (hp h').elim⟩
  choose t ht using hs
  exact ⟨t, Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr (ht p hp)⟩

private theorem exp_quotient (t R : ℝ) : ∃ (Q : ℂ → ℂ) (M : ℝ),
    Differentiable ℂ Q ∧ 0 ≤ M ∧ (∀ z : ℂ, |z.re| ≤ R → ‖Q z‖ ≤ M) ∧
    ∀ z, (z - 1) * Q z = Complex.exp (-(z * t)) - Complex.exp (-(t : ℂ)) := by
  let f := fun z : ℂ => Complex.exp (-(z * t))
  let Q := dslope f 1
  have hd : Differentiable ℂ Q := by
    rw [← differentiableOn_univ]
    apply (Complex.differentiableOn_dslope univ_mem).mpr
    unfold f
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn hd.continuous.continuousOn
  have he (z : ℂ) : (z - 1) * Q z = Complex.exp (-(z * t)) - Complex.exp (-(t : ℂ)) := by
    simpa [f, smul_eq_mul] using sub_smul_dslope f 1 z
  refine ⟨Q, max |B| (Real.exp (R * |t|) + Real.exp (-t)), hd, by positivity, ?_, he⟩
  intro z hz
  rcases le_total ‖z - 1‖ 1 with h | h
  · apply le_max_of_le_left
    exact (hB z (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_abs_self B)
  apply le_max_of_le_right
  apply (le_mul_of_one_le_left (norm_nonneg (Q z)) h).trans
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  gcongr
  exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))

theorem wallMultiplier_factor (J : Finset P) (t : P → ℝ) (R : ℝ) :
    ∃ (Q : Z → ℂ) (M : ℝ), Differentiable ℂ Q ∧ 0 ≤ M ∧
      (∀ z : Z, (∀ i, |(z i).re| ≤ R) → ‖Q z‖ ≤ M) ∧
      ∀ z, wallMultiplier J t z = coordinateDifferenceProduct J 1 z * Q z := by
  choose q m hd hm hb he using fun p => exp_quotient (t p) (R + R)
  let Q := fun z : Z => ∏ p ∈ J, q p (z p.1 - z p.2)
  refine ⟨Q, ∏ p ∈ J, m p, ?_, Finset.prod_nonneg (fun i _ => hm i), ?_, ?_⟩
  · unfold Q
    fun_prop (disch := exact hd _)
  · intro z hz
    unfold Q
    rw [Complex.norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p _
    apply hb
    rw [Complex.sub_re]
    exact (abs_sub _ _).trans (add_le_add (hz _) (hz _))
  · intro z
    unfold Q coordinateDifferenceProduct wallMultiplier
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (he p _).symm

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ}

/-- The coefficients after taking height differences extend across the
selected walls. The right endpoint stays clear of all walls. -/
theorem HasDominantBounds.multiplier_segment (H : C.HasDominantBounds g L)
    {B : HeightIntervalChart b} {x y : B.Centre} {δ : ℝ} (hδ : 0 < δ)
    (hx : Antitone (B.realSlots x)) (hy : Antitone (B.realSlots y))
    {J : Finset (Fin b × Fin b)} (hJ : J ⊆ dominantPairs L) (t : P → ℝ)
    (hxl : ∀ p ∈ dominantPairs L \ J, 1 + δ ≤ B.realSlots x p.1 - B.realSlots x p.2)
    (hyl : ∀ p ∈ dominantPairs L, 1 + δ ≤ B.realSlots y p.1 - B.realSlots y p.2) :
    ∃ G, C.HasRegularPlaneSegment G x y ∧ ∀ i v, G i (B.planeParameter y v) =
      wallMultiplier J t (B.planeParameter y v) * g i (B.planeParameter y v) := by
  let W := {s : Z | (fun i => (s i).re) ∈ segment ℝ (B.realSlots x) (B.realSlots y)}
  have hw (s : Z) (hs : s ∈ W) : Antitone (fun i => (s i).re) ∧
      (∀ i, |(s i).re| ≤ ‖B.realSlots x‖ + ‖B.realSlots y‖) ∧
      ∀ p ∈ dominantPairs L \ J, δ ≤ ‖s p.1 - s p.2 - 1‖ := by
    obtain ⟨u, v, hu, hv, he, hh⟩ := hs
    have hr (i) : (s i).re = u * B.realSlots x i + v * B.realSlots y i := congrFun hh.symm i
    refine ⟨fun i j hij => ?_, fun i => ?_, fun p hp => ?_⟩
    · dsimp only
      rw [hr, hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) hu) (mul_le_mul_of_nonneg_left (hy hij) hv)
    · rw [hr]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hu]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots x) i)
      · rw [abs_mul, abs_of_nonneg hv]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm (B.realSlots y) i)
    · have hp' := (Finset.mem_sdiff.mp hp).1
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
      linarith [mul_le_mul_of_nonneg_left (hxl p hp) hu,
        mul_le_mul_of_nonneg_left (hyl p hp') hv, congrArg (· * (1 + δ)) he]
  obtain ⟨U, R, A, N, ho, hU, ha, hR, hb⟩ := H.cancel hJ hδ hw
  obtain ⟨Q, M, hd, hm, hq, he⟩ := wallMultiplier_factor J t (‖B.realSlots x‖ + ‖B.realSlots y‖)
  refine ⟨fun i z => Q z * R i z, ⟨U, M * A, N, ho, by positivity,
    fun i => hd.differentiableOn.mul (hR i).1, ?_⟩, ?_⟩
  · intro z hz
    refine ⟨hU hz, fun i => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hq z (hw z hz).2.1) (hb z hz i) (norm_nonneg _) hm
  · intro i v
    have hmem : B.planeParameter y v ∈ W := by
      unfold W
      rw [Set.mem_ofPred_eq, funext (B.planeParameter_re_realSlots y v)]
      exact right_mem_segment ℝ _ _
    have hn : coordinateDifferenceProduct J 1 (B.planeParameter y v) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      apply sub_ne_zero.mpr
      intro heq
      have hh := congrArg Complex.re heq
      rw [Complex.sub_re, Complex.one_re, B.planeParameter_re_realSlots, B.planeParameter_re_realSlots] at hh
      linarith [hyl p (hJ hp)]
    dsimp only
    rw [(hR i).2 _ (hU hmem) hn, he]
    ring

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
