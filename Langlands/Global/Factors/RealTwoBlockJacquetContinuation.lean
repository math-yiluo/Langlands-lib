import Langlands.Global.Factors.RealTwoBlockJacquetGrowth
import Langlands.Analysis.DominatedHolomorphicIntegral

/-! # Convergence and continuation of the two-block Jacquet integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Topology

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa OpenCell

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "V" => (Fin (t + 1) × Fin (r + 1) → ℝ)

/-! ## The rectangle coordinates -/

/-- The sum of squares of the rectangle coordinates. -/
def sumSq (X : Fin (t + 1) × Fin (r + 1) → ℝ) : ℝ := ∑ i, ∑ j, X (i, j) ^ 2

theorem sumSq_nonneg (X : Fin (t + 1) × Fin (r + 1) → ℝ) : 0 ≤ sumSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_sumSq (X : Fin (t + 1) × Fin (r + 1) → ℝ) (p : Fin (t + 1) × Fin (r + 1)) :
    X p ^ 2 ≤ sumSq X := by
  obtain ⟨i, j⟩ := p
  calc X (i, j) ^ 2 ≤ ∑ j', X (i, j') ^ 2 :=
        Finset.single_le_sum (f := fun j' => X (i, j') ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
    _ ≤ sumSq X :=
        Finset.single_le_sum (f := fun i' => ∑ j', X (i', j') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_sq_le_sumSq (X : Fin (t + 1) × Fin (r + 1) → ℝ) : ‖X‖ ^ 2 ≤ sumSq X := by
  have h : ‖X‖ ≤ Real.sqrt (sumSq X) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun p => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_le_sumSq X p)
  calc ‖X‖ ^ 2 ≤ Real.sqrt (sumSq X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = sumSq X := Real.sq_sqrt (sumSq_nonneg X)

theorem continuous_sumSq : Continuous (sumSq (r := r) (t := t)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply (i, j)).pow 2

theorem finrank_rect : Module.finrank ℝ (Fin (t + 1) × Fin (r + 1) → ℝ) = (t + 1) * (r + 1) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Integrability of negative powers of `1 + ∑ X²` beyond half the dimension. -/
theorem integrable_one_add_sumSq_rpow (a : ℝˣ) {γ : ℝ} (hγ : (((t + 1) * (r + 1) : ℕ) : ℝ) < 2 * γ) :
    Integrable (fun X : Fin (t + 1) × Fin (r + 1) → ℝ => (1 + sumSq X) ^ (-γ)) (rectMeasure r t a) := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := Fin (t + 1) × Fin (r + 1) → ℝ)
    (μ := rectMeasure r t a) (r := 2 * γ) (by rw [finrank_rect]; exact hγ)
  have hγ0 : 0 ≤ γ := by
    have : (0 : ℝ) ≤ (((t + 1) * (r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine hint.mono' ((continuous_const.add continuous_sumSq).rpow_const fun X =>
    Or.inl (show (0 : ℝ) < 1 + sumSq X by linarith [sumSq_nonneg X]).ne').aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [sumSq_nonneg X]) _),
    show -(2 * γ) / 2 = -γ by ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_sq_le_sumSq X]) (by linarith)

/-! ## The integrand bound -/

theorem cellPoint_matrix (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    ∑ i, ∑ j, (Matrix.of fun i j => X (i, j) : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) i j ^ 2 =
      sumSq X := rfl

theorem norm_heightPower (s : ℂ) (g : G) :
    ‖heightPower ℝ r t s g‖ = leviModulus ℝ r t (leviOf g) ^ (s.re / ((r + t + 2 : ℕ) : ℝ)) := by
  rw [heightPower_eq_leviOf, Complex.norm_exp, Real.rpow_def_of_pos (leviModulus_pos _)]
  congr 1
  rw [Complex.re_mul_ofReal, Complex.div_natCast_re]
  ring

/-- Pointwise bound of the Jacquet integrand of a section of moderate growth. -/
theorem norm_jacquetIntegrand_le (ψ : ℝ → ℂ) (hψ : ∀ x, ‖ψ x‖ = 1) (f : G → ℂ) {C : ℝ}
    (hC : 0 ≤ C) {M : ℕ}
    (hf : ∀ g, ‖f g‖ ≤ C * Real.sqrt (leviModulus ℝ r t (leviOf g)) * realMatrixHeight g ^ M)
    (s : ℂ) (hs : 0 ≤ s.re) (X : Fin (t + 1) × Fin (r + 1) → ℝ) :
    ‖jacquetIntegrand ℝ r t ψ f s (Matrix.of fun i j => X (i, j))‖ ≤
      C * (2 * ((r + t + 2 : ℕ) : ℝ)) ^ M *
        (1 + sumSq X) ^ ((M : ℝ) - ((r + t + 2 : ℕ) : ℝ) / 4 - s.re / 2) := by
  set N : ℝ := ((r + t + 2 : ℕ) : ℝ) with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 1 ≤ r + t + 2)
  set S := sumSq X with hSdef
  have hS : 0 ≤ S := sumSq_nonneg X
  have hS1 : 0 < 1 + S := by linarith
  set δ := leviModulus ℝ r t (leviOf (cellPoint X)) with hδdef
  have hδ0 : 0 < δ := leviModulus_pos _
  have hδle : δ ≤ (1 + S) ^ (-(N / 2)) := by
    have h := leviModulus_leviOf_openCell_le (r := r) (t := t) (Matrix.of fun i j => X (i, j))
    rw [cellPoint_matrix] at h
    exact h
  have hH : realMatrixHeight (cellPoint X) ≤ 2 * N * (1 + S) := by
    have h := realMatrixHeight_openCell (r := r) (t := t) (Matrix.of fun i j => X (i, j))
    rw [cellPoint_matrix] at h
    change realMatrixHeight (cellPoint X) = 2 * ((r + t + 2 : ℝ) + S) at h
    rw [h]
    have hN' : (r + t + 2 : ℝ) = N := by rw [hNdef]; push_cast; ring
    rw [hN']
    nlinarith
  have hH0 : 0 ≤ realMatrixHeight (cellPoint X) :=
    le_trans (by norm_num) (one_le_realMatrixHeight (n := r + t + 1) (cellPoint X))
  rw [jacquetIntegrand_eq, norm_mul, norm_mul, Complex.norm_conj, hψ, mul_one, norm_heightPower]
  have hfX := hf (cellPoint X)
  have hpow : realMatrixHeight (cellPoint X) ^ M ≤ (2 * N) ^ M * (1 + S) ^ (M : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hH0 hH M
  have hδpow : Real.sqrt δ * δ ^ (s.re / N) ≤ (1 + S) ^ (-(N / 4) - s.re / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ0]
    calc δ ^ (1 / 2 + s.re / N) ≤ ((1 + S) ^ (-(N / 2))) ^ (1 / 2 + s.re / N) :=
          Real.rpow_le_rpow hδ0.le hδle (by positivity)
      _ = (1 + S) ^ (-(N / 4) - s.re / 2) := by
          rw [← Real.rpow_mul hS1.le]
          congr 1
          field_simp
          ring
  calc ‖f (cellPoint X)‖ * δ ^ (s.re / N)
      ≤ C * Real.sqrt δ * realMatrixHeight (cellPoint X) ^ M * δ ^ (s.re / N) :=
        mul_le_mul_of_nonneg_right hfX (by positivity)
    _ = C * realMatrixHeight (cellPoint X) ^ M * (Real.sqrt δ * δ ^ (s.re / N)) := by ring
    _ ≤ C * ((2 * N) ^ M * (1 + S) ^ (M : ℝ)) * (1 + S) ^ (-(N / 4) - s.re / 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hδpow (by positivity) (by positivity)
    _ = C * (2 * N) ^ M * (1 + S) ^ ((M : ℝ) - N / 4 - s.re / 2) := by
        rw [mul_assoc C, mul_assoc, mul_assoc, ← Real.rpow_add hS1]
        ring_nf

/-! ## Continuity in the rectangle coordinates -/

theorem continuous_rectMatrix :
    Continuous fun X : Fin (t + 1) × Fin (r + 1) → ℝ =>
      (Matrix.of fun i j => X (i, j) : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)

theorem continuous_openCellUnipotent_val {F : (Fin (t + 1) × Fin (r + 1) → ℝ) →
    Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ} (hF : Continuous F) :
    Continuous fun X => ((openCellUnipotent ℝ r t (F X) : G) :
      Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) := by
  simp_rw [openCellUnipotent_val]
  exact (continuous_const.matrix_fromBlocks hF continuous_const continuous_const).matrix_submatrix _ _

theorem continuous_cellPoint : Continuous (cellPoint (r := r) (t := t)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have h : (Units.val ∘ cellPoint (r := r) (t := t)) = fun X =>
        ((openCellWeyl ℝ r t : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) *
          ((openCellUnipotent ℝ r t (Matrix.of fun i j => X (i, j)) : G) :
            Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) := by
      funext X
      exact Units.val_mul _ _
    rw [h]
    exact continuous_const.matrix_mul (continuous_openCellUnipotent_val continuous_rectMatrix)
  · have h : (fun X => (((cellPoint (r := r) (t := t) X)⁻¹ : G) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ)) = fun X =>
        ((openCellUnipotent ℝ r t (-(Matrix.of fun i j => X (i, j))) : G) :
          Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) *
        (((openCellWeyl ℝ r t)⁻¹ : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) := by
      funext X
      rw [cellPoint, mul_inv_rev, openCellUnipotent_inv]
      exact Units.val_mul _ _
    rw [h]
    exact (continuous_openCellUnipotent_val continuous_rectMatrix.neg).matrix_mul continuous_const

theorem continuous_leviModulus_leviOf :
    Continuous fun g : G => leviModulus ℝ r t (leviOf g) := by
  have hc : Continuous fun g : G => Real.sqrt (leviModulus ℝ r t (leviOf g)) :=
    Complex.continuous_re.comp (contMDiff_sqrt_leviModulus (r := r) (t := t)).continuous
  have h : (fun g : G => leviModulus ℝ r t (leviOf g)) =
      fun g => Real.sqrt (leviModulus ℝ r t (leviOf g)) ^ 2 := by
    funext g
    rw [Real.sq_sqrt (leviModulus_pos _).le]
  rw [h]
  exact hc.pow 2

theorem continuous_heightPower (s : ℂ) : Continuous (heightPower ℝ r t s : G → ℂ) := by
  have h : (heightPower ℝ r t s : G → ℂ) = fun g => Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (leviModulus ℝ r t (leviOf g)) : ℂ)) := funext (heightPower_eq_leviOf s)
  rw [h]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_leviModulus_leviOf.log fun g => (leviModulus_pos _).ne'))).cexp

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

theorem continuous_jacquetIntegrand (a b : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (ζ₁ : Fin (r + 1) → ℂ) (ζ₂ : Fin (t + 1) → ℂ)
    (s : ℂ) :
    Continuous fun X : Fin (t + 1) × Fin (r + 1) → ℝ =>
      jacquetIntegrand ℝ r t (fun x => (realScaledCharacter b).complex x)
        (twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ) s (Matrix.of fun i j => X (i, j)) := by
  simp_rw [jacquetIntegrand_eq]
  refine (((contMDiff_twoBlockSection hφ).continuous.comp continuous_cellPoint).mul
    ((continuous_heightPower s).comp continuous_cellPoint)).mul ?_
  exact Complex.continuous_conj.comp ((realScaledCharacter b).continuous_complex.comp
    (continuous_apply _))

/-! ## Holomorphy in the block exponents -/

theorem differentiable_twoBlockSection (a : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {ζ₁ : ℂ → Fin (r + 1) → ℂ}
    {ζ₂ : ℂ → Fin (t + 1) → ℂ} (h₁ : Differentiable ℂ ζ₁) (h₂ : Differentiable ℂ ζ₂) (g : G) :
    Differentiable ℂ fun w => twoBlockSection a p₁ p₂ (ζ₁ w) (ζ₂ w) φ g := by
  obtain ⟨M₁, M₂, n₁, n₂, e₁, e₂, he₁, he₂, hsum⟩ := exists_leviMap_sum hφ
  unfold twoBlockSection
  simp_rw [hsum]
  exact (Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    ((differentiable_const _).mul ((differentiable_blockMap a p₁ (he₁ i) _).comp h₁)).mul
      ((differentiable_blockMap a p₂ (he₂ j) _).comp h₂)).const_mul _

theorem differentiable_linePath {n : ℕ} (z D : Fin n → ℂ) :
    Differentiable ℂ fun w : ℂ => fun i => z i + w * D i :=
  differentiable_pi.mpr fun _ => (differentiable_const _).add (differentiable_id.mul_const _)

/-- **Convergence and holomorphy along a line of block exponents.** For every radius there is a
half-plane of twists on which the Jacquet integrals of the sections along the line
`w ↦ (z₁ + w D₁, z₂ + w D₂)` converge for `|w| < R` and depend holomorphically on `w`. -/
theorem exists_jacquetIntegral_holomorphic (a b : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (z₁ D₁ : Fin (r + 1) → ℂ) (z₂ D₂ : Fin (t + 1) → ℂ)
    (R : ℝ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s : ℂ, σ < s.re →
      (∀ w ∈ Metric.ball (0 : ℂ) R, Integrable (fun X : Fin (t + 1) × Fin (r + 1) → ℝ =>
        jacquetIntegrand ℝ r t (fun x => (realScaledCharacter b).complex x)
          (twoBlockSection a p₁ p₂ (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) φ) s
          (Matrix.of fun i j => X (i, j))) (rectMeasure r t a)) ∧
      DifferentiableOn ℂ (fun w => ∫ X, jacquetIntegrand ℝ r t (fun x => (realScaledCharacter b).complex x)
          (twoBlockSection a p₁ p₂ (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) φ) s
          (Matrix.of fun i j => X (i, j)) ∂(rectMeasure r t a)) (Metric.ball (0 : ℂ) R) := by
  have hK₁ : IsCompact ((fun w : ℂ => fun i => z₁ i + w * D₁ i) '' Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).image (differentiable_linePath z₁ D₁).continuous
  have hK₂ : IsCompact ((fun w : ℂ => fun j => z₂ j + w * D₂ j) '' Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).image (differentiable_linePath z₂ D₂).continuous
  obtain ⟨C, hC, M, hb⟩ := exists_twoBlockSection_bound a hφ hK₁ hK₂
  set N : ℝ := ((r + t + 2 : ℕ) : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨2 * M + (((t + 1) * (r + 1) : ℕ) : ℝ) + 1, by positivity, fun s hs => ?_⟩
  have hs0 : 0 ≤ s.re := le_trans (by positivity) hs.le
  set γ : ℝ := N / 4 + s.re / 2 - M with hγdef
  have hγ : (((t + 1) * (r + 1) : ℕ) : ℝ) < 2 * γ := by rw [hγdef]; linarith
  have hbound := integrable_one_add_sumSq_rpow (r := r) (t := t) a hγ
  have hψ : ∀ x, ‖(fun x => (realScaledCharacter b).complex x) x‖ = 1 := fun x => by
    simp only [Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply, Circle.norm_coe]
  have hdom : ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ X : Fin (t + 1) × Fin (r + 1) → ℝ,
      ‖jacquetIntegrand ℝ r t (fun x => (realScaledCharacter b).complex x)
          (twoBlockSection a p₁ p₂ (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) φ) s
          (Matrix.of fun i j => X (i, j))‖ ≤ C * (2 * N) ^ M * (1 + sumSq X) ^ (-γ) := by
    intro w hw X
    have hw' : w ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hw
    have h := norm_jacquetIntegrand_le _ hψ _ hC
      (hb _ ⟨w, hw', rfl⟩ _ ⟨w, hw', rfl⟩) s hs0 X
    rw [show (M : ℝ) - N / 4 - s.re / 2 = -γ by rw [hγdef]; ring] at h
    exact h
  have hmain := Langlands.Analysis.dominatedHolomorphicIntegral (E := ℂ)
    (α := Fin (t + 1) × Fin (r + 1) → ℝ) (rectMeasure r t a) (Metric.ball (0 : ℂ) R)
    (fun w X => jacquetIntegrand ℝ r t (fun x => (realScaledCharacter b).complex x)
      (twoBlockSection a p₁ p₂ (fun i => z₁ i + w * D₁ i) (fun j => z₂ j + w * D₂ j) φ) s
      (Matrix.of fun i j => X (i, j)))
    (fun w => (continuous_jacquetIntegrand a b hφ _ _ s).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun X => by
      refine Differentiable.differentiableOn ?_
      simp_rw [jacquetIntegrand_eq]
      exact ((differentiable_twoBlockSection a hφ (differentiable_linePath z₁ D₁)
        (differentiable_linePath z₂ D₂) _).mul_const _).mul_const _)
    (fun w hw => by
      refine ⟨(R - ‖w‖) / 2, by
        have : ‖w‖ < R := by simpa using hw
        linarith, ?_, fun X => C * (2 * N) ^ M * (1 + sumSq X) ^ (-γ),
        hbound.const_mul _, Filter.Eventually.of_forall fun X q hq => ?_⟩
      · refine Metric.ball_subset_ball' ?_
        rw [dist_zero_right]
        linarith
      · refine hdom q ?_ X
        refine Metric.ball_subset_ball' (x := w) (ε₁ := 2 * ((R - ‖w‖) / 2)) ?_ hq
        rw [dist_zero_right]
        linarith)
  exact ⟨hmain.1, hmain.2⟩

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
