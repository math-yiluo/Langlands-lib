import Langlands.Analysis.RadialTaylorEstimate
import Langlands.Geometry.Manifold.LieGroupChartHaarBound
import Langlands.Representation.RealReductive.CartanTestWordBounds

/-!
# Evaluation estimates in the Cartan graph norms

Along the ray `t ↦ exp (t • Y)`, the derivatives of a smooth test function
are the iterates of the invariant derivative in the direction `Y`.
-/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.Geometry.Manifold
  Langlands.LinearLieGroup MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "D₀" => R.smoothTestFunctions
local notation "D₁" => R.invariantTestDerivative
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

theorem deriv_smoothTest_comp_exp_smul (Y : R.lieAlgebra) (f : D₀) :
    deriv (fun s : ℝ => (f : G → ℂ) (R.exp (s • Y))) =
      fun s => (D₁ Y f : G → ℂ) (R.exp (s • Y)) := by
  funext t
  simpa only [one_mul] using (R.hasDerivAt_mul_exp_smul
    (fun g => R.hasDerivAt_mul_exp_invariantTestDerivative Y f g) 1 t).deriv

theorem contDiff_smoothTest_comp_exp_smul (Y : R.lieAlgebra) (f : D₀) :
    ContDiff ℝ ∞ (fun s : ℝ => (f : G → ℂ) (R.exp (s • Y))) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing f with
  | zero =>
    exact contDiff_zero.mpr (f.2.1.continuous.comp (R.continuous_exp.comp
      (continuous_id.smul continuous_const)))
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, R.deriv_smoothTest_comp_exp_smul]
    refine ⟨fun t => ?_, by simp, ih (D₁ Y f)⟩
    simpa only [one_mul] using (R.hasDerivAt_mul_exp_smul
      (fun g => R.hasDerivAt_mul_exp_invariantTestDerivative Y f g) 1 t).differentiableAt

theorem iteratedDeriv_smoothTest_comp_exp_smul (Y : R.lieAlgebra) (f : D₀) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => (f : G → ℂ) (R.exp (s • Y))) =
      fun s => ((D₁ Y ^ m) f : G → ℂ) (R.exp (s • Y)) := by
  induction m generalizing f with
  | zero => simp [Module.End.one_apply]
  | succ m ih =>
    rw [iteratedDeriv_succ', R.deriv_smoothTest_comp_exp_smul, ih, pow_succ]
    rfl

variable {R}

namespace CasimirForm

variable (B : R.CasimirForm)

private theorem pow_sum_eq_sum_wordProduct
    {E : Type*} [Ring E] {ι : Type*} [Fintype ι] (Z : ι → E) (m : ℕ) :
    (∑ i, Z i) ^ m = ∑ w : Fin m → ι, wordProduct Z (List.ofFn w) := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    calc
      ∑ i, ∑ w : Fin m → ι, Z i * wordProduct Z (List.ofFn w) =
          ∑ p : ι × (Fin m → ι), wordProduct Z (List.ofFn (Fin.cons p.1 p.2)) := by
        rw [Fintype.sum_prod_type]
        simp only [List.ofFn_cons, wordProduct_cons]
      _ = _ := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => ι)) _ _ fun _ => rfl

local notation "T" => fun i => D₁ (B.sumOfSquaresDirection i)

/-- One minus the Cartan sum of squares acting on the smooth tests. -/
def shiftedCartanTestAction : Module.End ℂ D₀ := 1 - B.sumOfSquaresTestAction

local notation "P₀" => B.shiftedCartanTestAction

private theorem invariantTestDerivative_eq_sum (Y : R.lieAlgebra) :
    D₁ Y = ∑ i, ((B.sumOfSquaresBasis.repr Y i : ℝ) : ℂ) • T i := by
  classical
  let d : R.lieAlgebra →ₗ[ℝ] Module.End ℂ D₀ :=
    (R.envelopingTestAction.toLinearMap.restrictScalars ℝ).comp
      (((gen).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1))
  change d Y = _
  calc
    d Y = d (∑ i, B.sumOfSquaresBasis.repr Y i • B.sumOfSquaresBasis i) :=
      congrArg d (B.sumOfSquaresBasis.sum_repr Y).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change ((B.sumOfSquaresBasis.repr Y i : ℝ) : ℂ) • D₁ (B.sumOfSquaresBasis i) = _
      rw [B.sumOfSquaresBasis_apply]

private theorem wordProduct_smul_eq {ι : Type*} (Z : ι → Module.End ℂ D₀)
    (a : ι → ℂ) (w : List ι) :
    wordProduct (fun i => a i • Z i) w = (w.map a).prod • wordProduct Z w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [wordProduct_cons, List.map_cons, List.prod_cons, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (a i)]

theorem enorm_pow_invariantTestDerivative_le (Y : R.lieAlgebra) {c : ℝ}
    (hY : ∀ i, ‖B.sumOfSquaresBasis.repr Y i‖ ≤ c) (m : ℕ)
    (f : D₀) (g : G) :
    ‖((D₁ Y ^ m) f : G → ℂ) g‖ₑ ≤
      ENNReal.ofReal (c ^ m) *
        ∑ w : Fin m → B.SumOfSquaresIndex, ‖(wordProduct T (List.ofFn w) f : G → ℂ) g‖ₑ := by
  classical
  let a (i : B.SumOfSquaresIndex) : ℂ := B.sumOfSquaresBasis.repr Y i
  rw [B.invariantTestDerivative_eq_sum, pow_sum_eq_sum_wordProduct (fun i => a i • T i) m]
  have hsum : ((∑ w : Fin m → B.SumOfSquaresIndex,
      wordProduct (fun i => a i • T i) (List.ofFn w)) f : G → ℂ) g =
      ∑ w : Fin m → B.SumOfSquaresIndex,
        ((wordProduct (fun i => a i • T i) (List.ofFn w)) f : G → ℂ) g := by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  rw [hsum, Finset.mul_sum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [wordProduct_smul_eq, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, enorm_smul]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm, ← List.ofFn_comp' w a, List.prod_ofFn, norm_prod]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ∏ j : Fin m, ‖a (w j)‖ ≤ ∏ _j : Fin m, c :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
        simpa [a, Complex.norm_real] using hY (w j)
    _ = c ^ m := by simp

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]

local notation "j" => R.smoothTestToL2 μ
local notation "e" => R.smoothTestL2Equiv μ
local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "S" => B.cartanTestResolvent μ

section OpenPositive

variable [μ.IsOpenPosMeasure]

theorem wordProduct_sumOfSquaresTestDerivative_smoothTestL2Equiv (w : List B.SumOfSquaresIndex)
    (f : D₀) : wordProduct X w (e f) = e (wordProduct T w f) := by
  induction w with
  | nil => simp [Module.End.one_apply]
  | cons i w ih =>
    simp only [wordProduct_cons, Module.End.mul_apply, ih, sumOfSquaresTestDerivative,
      invariantTestL2Derivative_smoothTestL2Equiv]

variable [μ.IsMulRightInvariant]

theorem cartanTestResolvent_pow_apply_shiftedCartanTestAction_pow (m : ℕ) (f : D₀) :
    (S ^ m) (j ((P₀ ^ m) f)) = j f := by
  induction m generalizing f with
  | zero => simp [Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ', Module.End.mul_apply]
    exact (by
      rw [show S (j (P₀ ((P₀ ^ m) f))) = j ((P₀ ^ m) f) from
        B.cartanTestResolvent_apply_sub_sumOfSquaresTestAction μ ((P₀ ^ m) f)]
      exact ih f)

theorem norm_shiftedCartanTestAction_pow_le {m n : ℕ} (hmn : m ≤ n) (f : D₀) :
    ‖j ((P₀ ^ m) f)‖ ≤ ‖j ((P₀ ^ n) f)‖ := by
  have hlower (q : D₀) : ‖j q‖ ≤ ‖j (P₀ q)‖ := by
    calc
      ‖j q‖ = ‖S (j (P₀ q))‖ := congrArg norm
        (B.cartanTestResolvent_apply_sub_sumOfSquaresTestAction μ q).symm
      _ ≤ ‖S‖ * ‖j (P₀ q)‖ := (S).le_opNorm _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (norm_resolvent_le X)
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.trans (hlower _)

end OpenPositive

variable [μ.IsMulRightInvariant] [μ.IsHaarMeasure]

set_option maxHeartbeats 800000 in
private theorem exists_norm_eval_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : D₀,
      ‖(f : G → ℂ) 1‖ ≤ C * ‖j ((P₀ ^ (Module.finrank ℝ R.lieAlgebra + 1)) f)‖ := by
  classical
  let := R.t2Space
  let := R.secondCountableTopology
  let n := Module.finrank ℝ R.lieAlgebra
  let F := EuclideanSpace ℝ (Fin n)
  let L : R.lieAlgebra ≃L[ℝ] F := toEuclidean
  let e₀ := extChartAt 𝓘(ℝ, R.lieAlgebra) (1 : G)
  let ψ : F → G := R.exp ∘ L.symm
  have hψ : Continuous ψ := R.continuous_exp.comp L.symm.continuous
  obtain ⟨r, hr, _, a, ha, hν⟩ := exists_chartVolume_le_smul_haar (E := R.lieAlgebra) μ
  change ((volume : Measure F).restrict (closedBall (L (e₀ 1)) r)).map
    (e₀.symm ∘ L.symm) ≤ a • μ at hν
  have hx₀ : L (e₀ 1) = 0 := by rw [show e₀ 1 = 0 from R.extChartAt_self 1, map_zero]
  have hψ₀ : e₀.symm ∘ L.symm = ψ := by
    funext y
    simp only [e₀, ψ, Function.comp_apply, R.extChartAt_symm_apply, one_mul]
  rw [hx₀, hψ₀] at hν
  let Q : Set F := ball 0 r
  let ν := (volume : Measure F).restrict Q
  let V := (volume : Measure F) Q
  have hV₀ : V ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  have hdom : ν.map ψ ≤ a • μ :=
    (Measure.map_mono (Measure.restrict_mono_set _ ball_subset_closedBall) hψ.measurable).trans hν
  let coeff (i : B.SumOfSquaresIndex) : F →L[ℝ] ℝ :=
    (B.sumOfSquaresBasis.coord i).toContinuousLinearMap.comp L.symm.toContinuousLinearMap
  let c : ℝ := ∑ i, ‖coeff i‖ * r
  have hc (y : F) (hy : y ∈ Q) (i : B.SumOfSquaresIndex) :
      ‖B.sumOfSquaresBasis.repr (L.symm y) i‖ ≤ c := by
    have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le
    calc
      ‖B.sumOfSquaresBasis.repr (L.symm y) i‖ = ‖coeff i y‖ := rfl
      _ ≤ ‖coeff i‖ * ‖y‖ := (coeff i).le_opNorm _
      _ ≤ ‖coeff i‖ * r := mul_le_mul_of_nonneg_left hy' (norm_nonneg _)
      _ ≤ c := Finset.single_le_sum (fun i _ => mul_nonneg (norm_nonneg (coeff i)) hr.le)
        (Finset.mem_univ i)
  choose C hC hnorm using B.wordNorm_sumOfSquaresTestDerivative_le μ
  let κ (k : ℕ) := ENNReal.ofReal (c ^ k) * (V ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ))
  let A₀ : ℝ≥0∞ := ∑ k ∈ Finset.range (n + 2), radialTaylorWeight n k * κ k *
    ∑ _w : Fin k → B.SumOfSquaresIndex, ENNReal.ofReal (C k)
  have hκ (k : ℕ) : κ k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha))
  have hA₀ : A₀ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (radialTaylorWeight_ne_top _ _) (hκ k))
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  let C₀ := V⁻¹ * A₀
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hV₀) hA₀
  refine ⟨C₀.toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  let u := (f : G → ℂ) ∘ ψ
  let W (k : ℕ) (w : Fin k → B.SumOfSquaresIndex) := wordProduct T (List.ofFn w) f
  let M (k : ℕ) (y : F) := ENNReal.ofReal (c ^ k) *
    ∑ w : Fin k → B.SumOfSquaresIndex, ‖(W k w : G → ℂ) (ψ y)‖ₑ
  let N := ‖j ((P₀ ^ (n + 1)) f)‖ₑ
  have hM (k : ℕ) : Measurable (M k) :=
    (Finset.measurable_fun_sum _ fun w _ =>
      ((W k w).2.1.continuous.comp hψ).enorm.measurable).const_mul _
  have hray (y : F) : (fun t : ℝ => u (t • y)) =
      fun t => (f : G → ℂ) (R.exp (t • L.symm y)) := by
    funext t
    simp only [u, ψ, Function.comp_apply, map_smul]
  have hu (y : F) (_ : y ∈ Q) : ContDiff ℝ ∞ (fun t : ℝ => u (t • y)) := by
    rw [hray]
    exact R.contDiff_smoothTest_comp_exp_smul (L.symm y) f
  have hder (k : ℕ) (y : F) (hy : y ∈ Q) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDeriv k (fun s : ℝ => u (s • y)) t‖ₑ ≤ M k (t • y) := by
    rw [hray, R.iteratedDeriv_smoothTest_comp_exp_smul]
    simpa only [M, W, ψ, Function.comp_apply, map_smul] using
      B.enorm_pow_invariantTestDerivative_le (L.symm y) (hc y hy) k f
        (R.exp (t • L.symm y))
  have hSob := measure_ball_mul_enorm_le_radialTaylor (volume : Measure F)
    (r := r) (n := n) (by simp [F, n]) M hM hu hder
  have hzero : u 0 = (f : G → ℂ) 1 := by simp [u, ψ, R.exp_zero]
  rw [hzero] at hSob
  have hword (k : ℕ) (hk : k ≤ n + 1) (w : Fin k → B.SumOfSquaresIndex) :
      ‖j (W k w)‖ₑ ≤ ENNReal.ofReal (C k) * N := by
    rw [← ofReal_norm, show N = ENNReal.ofReal ‖j ((P₀ ^ (n + 1)) f)‖ from (ofReal_norm _).symm,
      ← ENNReal.ofReal_mul (hC k)]
    apply ENNReal.ofReal_le_ofReal
    have h := (norm_wordProduct_le_wordNorm X w (e f)).trans (hnorm k f)
    rw [B.wordProduct_sumOfSquaresTestDerivative_smoothTestL2Equiv μ, coe_smoothTestL2Equiv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (B.norm_shiftedCartanTestAction_pow_le μ hk f)
      (hC k))
  have hIword (k : ℕ) (hk : k ≤ n + 1) (w : Fin k → B.SumOfSquaresIndex) :
      ∫⁻ y in Q, ‖(W k w : G → ℂ) (ψ y)‖ₑ ≤
        (V ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (C k) * N) := by
    let q := W k w
    have hq : Continuous (q : G → ℂ) := q.2.1.continuous
    have hnormq : eLpNorm (q : G → ℂ) 2 μ = ‖j q‖ₑ :=
      (eLpNorm_congr_ae (R.smoothTestToL2_ae_eq μ q).symm).trans (Lp.enorm_def _).symm
    have hLp := eLpNorm_le_of_measure_le_smul hdom (f := (q : G → ℂ)) (p := 2)
    rw [eLpNorm_map_measure hq.aestronglyMeasurable hψ.measurable.aemeasurable,
      show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul, hnormq] at hLp
    calc
      ∫⁻ y in Q, ‖(q : G → ℂ) (ψ y)‖ₑ ≤ V ^ (1 / 2 : ℝ) * eLpNorm ((q : G → ℂ) ∘ ψ) 2 ν :=
        setLIntegral_enorm_le_measure_rpow_mul_eLpNorm volume (hq.comp hψ).aestronglyMeasurable
      _ ≤ V ^ (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * ‖j q‖ₑ) := mul_le_mul_right hLp _
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_right (hword k hk w) _
  have hIk (k : ℕ) (hk : k ≤ n + 1) :
      ∫⁻ y in Q, M k y ≤ κ k * (∑ _w : Fin k → B.SumOfSquaresIndex, ENNReal.ofReal (C k)) * N := by
    have hm (w : Fin k → B.SumOfSquaresIndex) :
        AEMeasurable (fun y : F => ‖(W k w : G → ℂ) (ψ y)‖ₑ) ν :=
      ((W k w).2.1.continuous.comp hψ).enorm.aemeasurable
    dsimp only [M]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ (fun w _ => hm w)]
    refine (mul_le_mul_right (Finset.sum_le_sum fun w _ => hIword k hk w) _).trans ?_
    simp only [κ, Finset.mul_sum, Finset.sum_mul, mul_assoc, le_rfl]
  have hmain : V * ‖(f : G → ℂ) 1‖ₑ ≤ A₀ * N := by
    refine hSob.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => by
      simpa only [mul_assoc] using mul_le_mul_right
        (hIk k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (radialTaylorWeight n k)
  have hmain' : ‖(f : G → ℂ) 1‖ₑ ≤ C₀ * N := by
    have h := mul_le_mul_right hmain (V⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hV₀ hV, one_mul] at h
    simpa only [C₀, mul_assoc] using h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₀ enorm_ne_top) hmain'
  simpa only [ENNReal.toReal_mul, toReal_enorm] using hreal

/-- Uniform point evaluation on the smooth test domain is bounded by the
graph norm of the shifted sum of squares to power `dim 𝔤 + 1`. -/
theorem exists_norm_eval_le_shiftedCartanTestAction_pow :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D₀) (g : G),
      ‖(f : G → ℂ) g‖ ≤ C * ‖j ((P₀ ^ (Module.finrank ℝ R.lieAlgebra + 1)) f)‖ := by
  obtain ⟨C, hC, hbound⟩ := B.exists_norm_eval_one_le μ
  refine ⟨C, hC, fun f g => ?_⟩
  let τ := R.leftTranslateSmoothTest g⁻¹
  have hcomm (q : D₀) : P₀ (τ q) = τ (P₀ q) := by
    dsimp only [τ]
    rw [shiftedCartanTestAction, LinearMap.sub_apply, LinearMap.sub_apply,
      Module.End.one_apply, Module.End.one_apply, B.sumOfSquaresTestAction_leftTranslateSmoothTest]
    exact ((R.leftTranslateSmoothTest g⁻¹).map_sub _ _).symm
  have hpow (m : ℕ) (q : D₀) : (P₀ ^ m) (τ q) = τ ((P₀ ^ m) q) := by
    induction m with
    | zero => simp [Module.End.one_apply]
    | succ m ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hcomm]
  calc
    ‖(f : G → ℂ) g‖ = ‖(τ f : G → ℂ) 1‖ := by
      dsimp only [τ]
      rw [R.leftTranslateSmoothTest_apply, inv_inv, mul_one]
    _ ≤ C * ‖j ((P₀ ^ (Module.finrank ℝ R.lieAlgebra + 1)) (τ f))‖ := hbound (τ f)
    _ = _ := by
      rw [hpow]
      dsimp only [τ]
      rw [R.smoothTestToL2_leftTranslateSmoothTest, (leftTranslateL2 μ g⁻¹).norm_map]

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
