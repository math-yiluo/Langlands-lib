import Langlands.Analysis.SquareIntegrableExponentialPolynomial
import Langlands.Analysis.PolynomialExponentialUniqueness
import Langlands.Analysis.PolynomialEvaluationSpanning
import Langlands.Analysis.PolynomialExponentialConeDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Strict decay along recession directions of a square-integrability region -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Polynomial
open Langlands.Global (polynomialFunctions)

namespace Langlands.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {U : Set V} {v : V}

/-- A nonzero direction in which every positive translation preserves the region. -/
def IsForwardDirection (U : Set V) (v : V) : Prop :=
  v ≠ 0 ∧ ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ U

/-- Slice an integrable function on the whole space along almost every parallel line.
Two shears put a positive integrable weight on the transverse variable. -/
theorem ae_integrable_parallel_lines {f : V → ℝ} (hf : Integrable f μ) (hv : v ≠ 0) :
    ∀ᵐ x ∂μ, Integrable (fun t : ℝ => f (x + t • v)) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let L := l.toContinuousLinearMap
  have hL : L v = 1 := hl
  have h₁ : MeasurePreserving (fun p : ℝ × V => (p.1, p.2 + p.1 • v))
      (volume.prod μ) (volume.prod μ) :=
    (MeasurePreserving.id volume).skew_product (g := fun t x => x + t • v)
      (by fun_prop) (Eventually.of_forall fun t => (measurePreserving_add_right μ (t • v)).map_eq)
  have h₂ : MeasurePreserving (fun p : V × ℝ => (p.1, p.2 + -L p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x t => t + -L x)
      (by fun_prop) (Eventually.of_forall fun x => (measurePreserving_add_right volume (-L x)).map_eq)
  let g (t : ℝ) := Real.exp (-1 * t ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have h := (h₂.comp (Measure.measurePreserving_swap.comp h₁)).integrable_comp_of_integrable
    (hf.mul_prod hg)
  filter_upwards [h.prod_left_ae] with x hx
  apply (integrable_mul_const_iff (c := g (-L x)) (isUnit_iff_ne_zero.mpr
    (Real.exp_ne_zero _)) _).mp
  refine hx.congr (Eventually.of_forall fun t => ?_)
  change f (x + t • v) * g (t + -L (x + t • v)) = f (x + t • v) * g (-L x)
  rw [map_add, map_smul, hL, smul_eq_mul, mul_one, neg_add_rev, ← add_assoc, add_neg_cancel,
    zero_add]

theorem IsForwardDirection.ae_memLp_ray (hv : IsForwardDirection U v) (hU : MeasurableSet U)
    {f : V → ℂ} (hf : MemLp f 2 (μ.restrict U)) (hc : Continuous f) :
    ∀ᵐ x ∂μ.restrict U, MemLp (fun t : ℝ => f (x + t • v)) 2 (volume.restrict (Set.Ici 0)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hi' := (integrable_indicator_iff hU).mpr hi
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (ae_integrable_parallel_lines hi' hv.1)]
    with x hx h
  refine (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
  refine h.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact Set.indicator_of_mem (hv.2 x hx t ht) _

open PolyExpLimit

variable {K : Finset (V →ₗ[ℝ] ℂ)} {P : (V →ₗ[ℝ] ℂ) → V → ℂ} {m : ℕ}

omit [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_exp_sum (hp : ∀ k ∈ K, P k ∈ polynomialFunctions V m) :
    Continuous (fun x => ∑ k ∈ K, P k x * Complex.exp (k x)) :=
  continuous_finsetSum _ fun k hk =>
    (continuous_of_mem_polynomialFunctions (hp k hk)).mul
      (Complex.continuous_exp.comp k.continuous_of_finiteDimensional)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- At one base point, vanishing can only be inferred for a whole fiber of the slope. -/
private theorem fiber_vanishes (hp : ∀ k ∈ K, P k ∈ polynomialFunctions V m)
    {x : V} (hx : MemLp (fun t : ℝ =>
      ∑ k ∈ K, P k (x + t • v) * Complex.exp (k (x + t • v))) 2 (volume.restrict (Set.Ici 0)))
    {κ : V →ₗ[ℝ] ℂ} (hk : κ ∈ K) (hz : 0 ≤ (κ v).re) :
    ∑ k ∈ K.filter (fun k => k v = κ v), P k x * Complex.exp (k x) = 0 := by
  classical
  have hline (k : V →ₗ[ℝ] ℂ) : ∃ q : ℂ[X], k ∈ K →
      ∀ t : ℝ, P k (x + t • v) = q.eval (t : ℂ) := by
    by_cases h : k ∈ K
    · obtain ⟨q, -, hq⟩ := exists_line_poly (hp k h) x v
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose q hq using hline
  let z (k : V →ₗ[ℝ] ℂ) := k v
  let p (a : ℂ) := ∑ k ∈ K.filter (fun k => z k = a), q k * C (Complex.exp (k x))
  have he (t : ℝ) : ∑ k ∈ K, P k (x + t • v) * Complex.exp (k (x + t • v)) =
      expPolynomial (K.image z) id p t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := K.image z)
      (fun i hi => Finset.mem_image_of_mem z hi), expPolynomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [p, id]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k h => ?_
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp h
    rw [hq k hmem, map_add, map_smul, Complex.real_smul, Complex.exp_add, eval_mul, eval_C,
      ← show k v = a from heq]
    ring
  rw [funext he] at hx
  have hzero := squareIntegrableExponentialPolynomial (K.image z) id (Set.injOn_id _) p hx
    (z κ) (Finset.mem_image_of_mem z hk) hz
  have hval := congrArg (fun r : ℂ[X] => r.eval 0) hzero
  dsimp only [p, z] at hval
  rw [eval_finsetSum, eval_zero] at hval
  refine Eq.trans (Finset.sum_congr rfl fun k h => ?_) hval
  rw [eval_mul, eval_C]
  simpa using congrArg (fun a => a * Complex.exp (k x)) (hq k (Finset.mem_filter.mp h).1 0)

/-- Square integrability excludes nondecaying exponents even when several distinct
linear forms agree on the direction in question. -/
theorem IsForwardDirection.coefficient_eq_zero (hv : IsForwardDirection U v)
    (hU : IsOpen U) (hne : U.Nonempty) (hp : ∀ k ∈ K, P k ∈ polynomialFunctions V m)
    (hf : MemLp (fun x => ∑ k ∈ K, P k x * Complex.exp (k x)) 2 (μ.restrict U))
    {κ : V →ₗ[ℝ] ℂ} (hk : κ ∈ K) (hz : 0 ≤ (κ v).re) : P κ = 0 := by
  classical
  let S := K.filter fun k => k v = κ v
  let g (x : V) := ∑ k ∈ S, P k x * Complex.exp (k x)
  have hS : ∀ k ∈ S, P k ∈ polynomialFunctions V m :=
    fun k h => hp k (Finset.mem_filter.mp h).1
  have ha : g =ᵐ[μ.restrict U] (fun _ => 0) := by
    filter_upwards [hv.ae_memLp_ray hU.measurableSet hf (continuous_exp_sum hp)] with x hx
    exact fiber_vanishes hp hx hk hz
  have ho := Measure.eqOn_open_of_ae_eq ha hU (continuous_exp_sum hS).continuousOn
    continuousOn_const
  have hg : g ∈ loose V := by
    have he : g = ∑ k ∈ S, fun x => P k x * Complex.exp (k x) := by
      ext x
      simp [g]
    rw [he]
    exact Submodule.sum_mem _ fun k h => pol_mul_exp_mem_loose (hS k h) k
  have hg0 : ∀ x, g x = 0 := eq_zero_of_eqOn_open hg hU hne fun _ h => ho h
  exact funext (eq_zero_of_sum_eq_zero S P hS hg0 κ (Finset.mem_filter.mpr ⟨hk, rfl⟩))

/-- All nonzero recession directions impose strict inequalities on the same
reduced presentation, with no increase of the total degree budget. -/
theorem IsPolyExpWithin.decaying_exponents {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hU : IsOpen U) (hne : U.Nonempty)
    (hi : MemLp f 2 (μ.restrict U)) :
    IsPolyExpWithin {k ∈ A | ∀ v, IsForwardDirection U v → (k v).re < 0} l f := by
  obtain ⟨K, D, R, hK, hR, hD, he, hnonzero⟩ := hf.exists_reduced
  refine isPolyExpWithin_of_finset K D R (fun k hk => ⟨hK k hk, ?_⟩) hR hD he
  intro v hv
  by_contra! hz
  have hR' : ∀ k ∈ K, R k ∈ polynomialFunctions V (∑ k ∈ K, D k) := fun k hk =>
    pol_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk) (hR k hk)
  rw [funext he] at hi
  have h0 := hv.coefficient_eq_zero hU hne hR' hi hk hz
  obtain ⟨x, hx⟩ := hnonzero k hk
  exact hx (congrFun h0 x)

/-- For a finite common set of possible exponents, one positive decay rate
and one box constant suffice for every square-integrable member. -/
theorem exists_uniform_decay_of_memLp {A : Set (V →ₗ[ℝ] ℂ)} (hA : A.Finite)
    (hU : IsOpen U) (hne : U.Nonempty) {r : ℕ} (w : Fin r → V)
    (hw : ∀ j, IsForwardDirection U (w j)) (l : ℕ) {h : ℝ} (hh : 0 < h) (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ f : V → ℂ, IsPolyExpWithin A l f →
      MemLp f 2 (μ.restrict U) → ∀ (u : V) (M : ℝ),
      (∀ s : Fin r → ℝ, (∀ j, 0 ≤ s j ∧ s j ≤ l * h) → ‖f (u + ∑ j, s j • w j)‖ ≤ M) →
      ∀ t : Fin r → ℝ, (∀ j, 0 ≤ t j) →
        ‖f (u + ∑ j, t j • w j)‖ ≤ C * M * Real.exp (-γ * ∑ j, t j) := by
  classical
  let B := {k ∈ A | ∀ v, IsForwardDirection U v → (k v).re < 0}
  have hB : B.Finite := hA.subset fun _ hk => hk.1
  let _ := hB.fintype
  let gap (p : B × Fin r) := -(p.1.val (w p.2)).re
  let S := insert (1 : ℝ) (Finset.univ.image gap)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hS
  have hδ : 0 < δ := by
    have hm : δ ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact h1.symm ▸ zero_lt_one
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    rw [← hp]
    exact neg_pos.mpr (p.1.property.2 _ (hw p.2))
  have hd (k) (hk : k ∈ B) (j) : (k (w j)).re ≤ -δ := by
    let p : B × Fin r := (⟨k, hk⟩, j)
    have hle : δ ≤ -(k (w j)).re :=
      Finset.min'_le S (gap p) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem gap (Finset.mem_univ p)))
    simpa only [neg_neg] using neg_le_neg hle
  obtain ⟨C, hC, hc⟩ := exists_polyExp_cone_bound B w hδ hd l hh
  exact ⟨δ / 2, C, half_pos hδ, hC, fun f hf hi =>
    hc f (hf.decaying_exponents hU hne hi)⟩

end Langlands.Analysis
