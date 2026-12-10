import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialSubalgebra
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Multiplicative maps in small exponential coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Metric NormedSpace Set
open scoped Topology

variable {F A B : Type*} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
  [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra F B] [IsUltrametricDist B] [CompleteSpace B]

/-- In exponential coordinates, a map agrees near zero with its linear term. -/
def CommutesWithExponentialNearZero (f : A → B) (D : A →L[F] B) : Prop :=
  ∀ᶠ x in 𝓝 (0 : A), f (exp x) = exp (D x)

private theorem exp_nsmul_in_ball {C : Type*} [NormedRing C] [NormedAlgebra F C]
    [CompleteSpace C] {r : ℝ}
    (hball : closedBall (0 : C) r ⊆ eball 0 (expSeries F C).radius)
    {x : C} (hx : x ∈ closedBall (0 : C) r) (n : ℕ) :
    exp (n • x) = exp x ^ n := by
  have hnx (m : ℕ) : m • x ∈ closedBall (0 : C) r := by
    rw [mem_closedBall, dist_zero_right, ← Nat.cast_smul_eq_nsmul F, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F m)).trans
      (by simpa only [mem_closedBall, dist_zero_right] using hx)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcomm : Commute (n • x) x := by
        rw [← Nat.cast_smul_eq_nsmul F]
        exact (Commute.refl x).smul_left _
      rw [succ_nsmul, exp_add_of_commute_of_mem_ball
        hcomm (hball (hnx n)) (hball hx), ih, pow_succ]

/-- A differentiable multiplicative map intertwines the exponential and its differential
at the identity over an ultrametric field with a nonzero natural number of norm below one. -/
theorem commutesWithExponentialNearZero_of_hasFDerivAt
    (f : A →* B) (D : A →L[F] B) (hf : HasFDerivAt f D 1)
    {p : ℕ} (hp : p ≠ 0) (hpn : ‖(p : F)‖ < 1) :
    CommutesWithExponentialNearZero f D := by
  have hA := hasFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
  have hB := hasFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F B)
  obtain ⟨rA, hrA, hballA⟩ := smallExponentialSubalgebra (F := F) (A := A)
  obtain ⟨rB, hrB, hballB⟩ := smallExponentialSubalgebra (F := F) (A := B)
  obtain ⟨hconvB, hchartB⟩ := hballB rB hrB le_rfl
  obtain ⟨e, he⟩ := hchartB ⊤ isClosed_univ
  have hnear : ∀ᶠ x in 𝓝 (0 : A), f (exp x) - 1 ∈ closedBall (0 : B) rB := by
    have h : ContinuousAt (fun x : A => f (exp x) - 1) 0 :=
      (hf.continuousAt.comp_of_eq hA.continuousAt exp_zero).sub_const 1
    apply h.tendsto.eventually
    simpa only [Function.comp_apply, exp_zero, map_one, sub_self] using
      (show ∀ᶠ z in 𝓝 (0 : B), z ∈ closedBall (0 : B) rB from closedBall_mem_nhds 0 hrB)
  filter_upwards [closedBall_mem_nhds (0 : A) hrA, hnear] with x hx hfx
  let z : (closedBall (0 : B) rB ∩ ((⊤ : Subalgebra F B) : Set B) : Set B) :=
    ⟨f (exp x) - 1, hfx, by simp⟩
  let y := e.symm z
  have hy : exp (y : B) = f (exp x) := sub_left_inj.mp
    ((he y).symm.trans (congrArg Subtype.val (e.apply_symm_apply z)))
  have hdiff_x : HasDerivAt (fun t : F => exp (t • x)) x 0 := by
    simpa using! hA.comp_hasDerivAt_of_eq (0 : F) ((hasDerivAt_id' (0 : F)).smul_const x) (by simp)
  have hdiff_y : HasDerivAt (fun t : F => exp (t • (y : B))) (y : B) 0 := by
    simpa using! hB.comp_hasDerivAt_of_eq (0 : F) ((hasDerivAt_id' (0 : F)).smul_const (y : B))
      (by simp)
  have hdiff_f : HasDerivAt (fun t : F => f (exp (t • x))) (D x) 0 := by
    exact hf.comp_hasDerivAt_of_eq (0 : F) hdiff_x (by simp)
  have hpow : Tendsto (fun n : ℕ => (p : F) ^ n) atTop (𝓝[≠] (0 : F)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpn,
      Eventually.of_forall fun n => mem_compl_singleton_iff.mpr (pow_ne_zero n (Nat.cast_ne_zero.mpr hp))⟩
  have hvalues (n : ℕ) : f (exp (((p : F) ^ n) • x)) = exp (((p : F) ^ n) • (y : B)) := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      exp_nsmul_in_ball (hballA rA hrA le_rfl).1 hx,
      exp_nsmul_in_ball hconvB y.property.1, map_pow, hy]
  have hlimit_f := hdiff_f.tendsto_slope_zero.comp hpow
  have hlimit_y := hdiff_y.tendsto_slope_zero.comp hpow
  have hD : D x = (y : B) := by
    refine tendsto_nhds_unique (hlimit_f.congr (fun n => ?_)) hlimit_y
    simp only [Function.comp_apply, zero_add, zero_smul, exp_zero, map_one, hvalues]
  rw [hD, hy]

end Langlands.HarmonicAnalysis.UnitConjugation
