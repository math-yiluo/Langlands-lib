import Langlands.Analysis.AnalyticFactorialDerivativeBounds
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Mathlib.Data.Nat.Choose.Bounds

/-! # Holomorphic one-parameter orbits of compact-finite unitary vectors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set Langlands.Analysis
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G)

local notation "V" => harishChandraSpace R π.toFrechet

private theorem iteratedDeriv_orbitCoefficient (X : R.lieAlgebra) (y : V)
    (ℓ : π.Space →L[ℂ] ℂ) (n : ℕ) :
    let D := harishChandraLieOperator R π.toFrechet X
    iteratedDeriv n (fun t : ℝ => ℓ (π.action (R.exp (t • X)) y.val)) =
      fun t => ℓ (π.action (R.exp (t • X)) ((D ^ n) y).val) := by
  intro D
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hD : HasLieDerivativeFrechet R π.toFrechet X ((D ^ n) y).val (D ((D ^ n) y)).val :=
      hasLieDerivativeFrechet_of_mem (((D ^ n) y).property.2) X
    have h := R.hasDerivAt_coeff_mul_exp_smul ℓ (1 : G) hD t
    rw [pow_succ', Module.End.mul_apply]
    simpa only [one_mul, HilbertRepresentation.toFrechet] using h.deriv

private theorem factorial_two_mul_le (n : ℕ) :
    ((2 * n).factorial : ℝ) ≤ (2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) ^ 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega] at h
  rw [← h]
  push_cast
  rw [pow_two, ← mul_assoc]
  gcongr
  exact_mod_cast Nat.choose_le_two_pow (2 * n) n

private theorem directionalFactorialBound (hu : π.IsUnitary)
    (ha : IsAdmissibleLC π.action R.maximalCompact) (X : R.lieAlgebra) (y : V) :
    let D := harishChandraLieOperator R π.toFrechet X
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ,
      ‖hcSubtype R π ((D ^ n) y)‖ ≤ C * A ^ n * n.factorial := by
  intro D
  let ℓ : π.Space →L[ℂ] ℂ := innerSL ℂ y.val
  let f (t : ℝ) := ℓ (π.action (R.exp (t • X)) y.val)
  let hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hf : AnalyticAt ℝ f 0 := R.analyticAt_matrixCoeff_exp ha hHC ℓ y X
  obtain ⟨r, hr, C, hC, A, hA, hfB⟩ := exists_ball_hasFactorialDerivativeBoundsOn_of_analyticAt hf
  have hskew (a b : V) :
      ⟪hcSubtype R π (D a), hcSubtype R π b⟫_ℂ = -⟪hcSubtype R π a, hcSubtype R π (D b)⟫_ℂ := by
    apply eq_neg_of_add_eq_zero_left
    exact inner_add_inner_eq_zero_of_hasLieDerivativeFrechet (H := π) hu
      (hasLieDerivativeFrechet_of_mem a.property.2 X)
      (hasLieDerivativeFrechet_of_mem b.property.2 X)
  have hshift (n : ℕ) (a b : V) : ⟪hcSubtype R π ((D ^ n) a), hcSubtype R π b⟫_ℂ =
      (-1 : ℂ) ^ n * ⟪hcSubtype R π a, hcSubtype R π ((D ^ n) b)⟫_ℂ := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      calc
        _ = -⟪hcSubtype R π ((D ^ n) a), hcSubtype R π (D b)⟫_ℂ := by
          rw [pow_succ', Module.End.mul_apply, hskew]
        _ = -((-1 : ℂ) ^ n * ⟪hcSubtype R π a, hcSubtype R π ((D ^ n) (D b))⟫_ℂ) := by
          rw [ih]
        _ = _ := by
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ' (-1 : ℂ), neg_one_mul, neg_mul]
  refine ⟨Real.sqrt C, 2 * A, Real.sqrt_pos.mpr hC, by positivity, fun n => ?_⟩
  have hnorm := congrArg norm (hshift n y ((D ^ n) y))
  rw [← Module.End.mul_apply, ← pow_add, ← two_mul, inner_self_eq_norm_sq_to_K,
    norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
  have hd := hfB.norm_iteratedFDeriv_apply_le (mem_ball_self hr) (fun _ : Fin (2 * n) => (1 : ℝ))
  rw [← iteratedDeriv_eq_iteratedFDeriv, R.iteratedDeriv_orbitCoefficient π X y ℓ (2 * n)] at hd
  simp only [norm_one, Finset.prod_const_one, mul_one, zero_smul, R.exp_zero, map_one,
    one_apply_eq_self] at hd
  have hsq : ‖hcSubtype R π ((D ^ n) y)‖ ^ 2 ≤
      (Real.sqrt C * (2 * A) ^ n * (n.factorial : ℝ)) ^ 2 := by
    rw [hnorm]
    refine hd.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, ← pow_mul, mul_comm n 2, mul_pow]
    calc
      C * A ^ (2 * n) * ((2 * n).factorial : ℝ) ≤
          C * A ^ (2 * n) * (2 ^ (2 * n) * (n.factorial : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (factorial_two_mul_le n) (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- In a unitary admissible representation, the orbit of a Harish-Chandra
vector along a fixed real Lie direction extends to a bounded holomorphic
map into the Hilbert space on a disk about zero. -/
def UnitaryCompactFiniteHolomorphicOrbitStatement : Prop :=
  π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ (X : R.lieAlgebra) (y : V),
      ∃ (r C : ℝ) (F : ℂ → π.Space), 0 < r ∧ 0 ≤ C ∧
        DifferentiableOn ℂ F (ball 0 r) ∧ (∀ z ∈ ball 0 r, ‖F z‖ ≤ C) ∧
        ∀ t : ℝ, |t| < r → F (t : ℂ) = π.action (R.exp (t • X)) y.val

set_option maxHeartbeats 1300000 in
theorem unitaryCompactFiniteHolomorphicOrbit : UnitaryCompactFiniteHolomorphicOrbitStatement R π := by
  intro hu ha X y
  let D := harishChandraLieOperator R π.toFrechet X
  obtain ⟨C, A, hC, hA, hbound⟩ := R.directionalFactorialBound π hu ha X y
  let p : FormalMultilinearSeries ℂ ℂ π.Space := fun n =>
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).smulRight
      ((n.factorial : ℂ)⁻¹ • hcSubtype R π ((D ^ n) y))
  have hp (n : ℕ) : ‖p n‖ ≤ C * A ^ n := by
    simp only [p, ContinuousMultilinearMap.norm_smulRight, ContinuousMultilinearMap.norm_mkPiAlgebraFin,
      one_mul, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * (C * A ^ n * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr (by positivity))
      _ = _ := by rw [← div_eq_inv_mul, mul_div_cancel_right₀ _ (by positivity)]
  let r : ℝ≥0 := ⟨(2 * A)⁻¹, by positivity⟩
  have hr : 0 < (r : ℝ) := show 0 < (2 * A)⁻¹ by positivity
  have hrA : (r : ℝ) * A = 1 / 2 := by
    change (2 * A)⁻¹ * A = _
    field_simp [hA.ne']
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_eventually_le C (Eventually.of_forall fun n => ?_)
    calc
      _ ≤ C * A ^ n * (r : ℝ) ^ n := by gcongr; exact hp n
      _ = C * (1 / 2 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm A, hrA]
      _ ≤ C := mul_le_of_le_one_right hC.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hball {z : ℂ} (hz : z ∈ ball 0 (r : ℝ)) : z ∈ eball 0 p.radius :=
    (eball_subset_eball hrad) (by simpa only [Metric.eball_coe] using hz)
  have hAnalytic : AnalyticOnNhd ℂ p.sum (ball 0 (r : ℝ)) := p.analyticOnNhd.mono (fun _ => hball)
  refine ⟨r, 2 * C, p.sum, hr, by positivity, hAnalytic.differentiableOn, ?_, ?_⟩
  · intro z hz
    have hzA : ‖z‖ * A ≤ 1 / 2 := by
      rw [← hrA]
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le hA.le
    let term (n : ℕ) := p n (fun _ => z)
    have hterm (n : ℕ) : ‖term n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
      calc
        _ ≤ ‖p n‖ * ‖z‖ ^ n := by simpa [term] using (p n).le_opNorm (fun _ => z)
        _ ≤ C * A ^ n * ‖z‖ ^ n := by gcongr; exact hp n
        _ = C * (‖z‖ * A) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm A]
        _ ≤ _ := by gcongr
    have hsum := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C
    have ht := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    change ‖∑' n, term n‖ ≤ _
    refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hterm hsum).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    ring
  · intro t ht
    apply ext_inner_left ℂ
    intro x
    let ℓ : π.Space →L[ℂ] ℂ := innerSL ℂ x
    let f (t : ℝ) := ℓ (π.action (R.exp (t • X)) y.val)
    let hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
    have hf (t₀ : ℝ) : AnalyticAt ℝ f t₀ := by
      let a := R.exp (t₀ • X)
      have h := R.analyticAt_matrixCoeff_exp ha hHC (ℓ.comp (π.action a)) y X
      have he : f = fun t => (ℓ.comp (π.action a)) (π.action (R.exp ((t - t₀) • X)) y.val) := by
        funext q
        change ℓ (π.action (R.exp (q • X)) (hcSubtype R π y)) =
          ℓ ((π.action a * π.action (R.exp ((q - t₀) • X))) (hcSubtype R π y))
        rw [← map_mul, ← R.exp_add_smul, add_sub_cancel]
      rw [he]
      exact h.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t₀)
    let g (t : ℝ) := ℓ (p.sum (t : ℂ))
    have hg : AnalyticOnNhd ℝ g (ball 0 (r : ℝ)) := by
      intro q hq
      have hqc : (q : ℂ) ∈ ball 0 (r : ℝ) := by
        rwa [mem_ball_zero_iff, Complex.norm_real, ← mem_ball_zero_iff]
      have hℓ : AnalyticAt ℂ ℓ (p.sum (q : ℂ)) := ℓ.analyticAt _
      have han : AnalyticAt ℂ (fun z => ℓ (p.sum z)) (q : ℂ) :=
        hℓ.comp (hAnalytic _ hqc)
      exact (han.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt q)
    have hevent : f =ᶠ[𝓝 (0 : ℝ)] g := by
      obtain ⟨q, R₀, hq⟩ := hf 0
      filter_upwards [eball_mem_nhds (0 : ℝ) hq.r_pos, ball_mem_nhds (0 : ℝ) hr] with a ha' hb'
      have hc : (a : ℂ) ∈ ball 0 (r : ℝ) := by
        rwa [mem_ball_zero_iff, Complex.norm_real, ← mem_ball_zero_iff]
      have hs := hq.hasSum_iteratedFDeriv ha'
      have hpSum := (FormalMultilinearSeries.hasFPowerSeriesOnBall p
        (lt_of_lt_of_le (by exact_mod_cast hr) hrad)).hasSum (hball hc)
      have he (n : ℕ) :
          (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => a) =
            ℓ (p n (fun _ => (a : ℂ))) := by
        rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, R.iteratedDeriv_orbitCoefficient π X y ℓ n]
        simp only [p, D, hcSubtype_apply, ContinuousMultilinearMap.smulRight_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
          zero_smul, R.exp_zero, map_one, one_apply_eq_self,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul,
          Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
        ring
      have hℓSum := ℓ.hasSum hpSum
      rw [← funext he] at hℓSum
      simpa only [g, zero_add] using hs.unique hℓSum
    have heq := (show AnalyticOnNhd ℝ f (ball 0 (r : ℝ)) from fun q _ => hf q)
      |>.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : ℝ) _).isPreconnected
        (mem_ball_self hr) hevent
    exact (heq (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using ht))).symm

end Langlands.RealReductive.RealReductiveGroup
