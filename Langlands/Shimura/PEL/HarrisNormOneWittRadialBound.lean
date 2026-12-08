import Langlands.Analysis.WittRadicalPowerWeight
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer
import Langlands.Shimura.PEL.HarrisNormOneWittUnfolding
import Langlands.Shimura.PEL.HarrisRealWittCoordinates
import Langlands.Shimura.Unitary.HarrisBallBoostAdjoint

/-! # The radial bound on a radical translate of a split element -/

noncomputable section

open NumberField Matrix Topology MeasureTheory MeasureTheory.Measure
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct ENNReal Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "Mid" => Middle a b
local notation "V" => (Mid → ℂ) × ℝ
local notation "B" => ℝ ⊗[ℚ] A
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "M" => harrisRealNormalizedLevi D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "e" => D.realMatrixEquiv C
local notation "W" => harrisRealWittEvaluation D C
local notation "X" => harrisRealUnipotentExp D C
local notation "LInc" => harrisNormOneWittLeviInclusion D C
local notation "NInc" => harrisNormOneWittUnipotentInclusion D C
local notation "μN" => harrisRealUnipotentHaar D C

private local instance : Fintype I := Fintype.ofFinite I

/-- The split one-parameter subgroup in the signed norm-one group. -/
def harrisNormOneWittSplit (t : ℝ) : G₁ :=
  LInc (Multiplicative.ofAdd t, 1)

local notation "S" => harrisNormOneWittSplit D C

theorem harrisNormOneWittSplit_add (t s : ℝ) : S (t + s) = S t * S s := by
  simp only [harrisNormOneWittSplit, ← map_mul, Prod.mk_mul_mk, one_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem wittMatrix_splitPoint (t : ℝ) :
    W ((D.pointsExp C (t • harrisRealSplitGenerator D C)).val.1 : B) =
      harrisBallWittDiagonal r t := by
  let : CompleteSpace Mat := FiniteDimensional.complete ℂ Mat
  change W (D.realExp C (t • (harrisRealSplitGenerator D C : B))) = _
  rw [harrisRealWittEvaluation_apply, D.realMatrixEquiv_realExp C, map_smul, Pi.exp_def]
  change (wittConjugation hab).symm
    (NormedSpace.exp (t • e (harrisRealSplitGenerator D C : B) d)) = _
  have hg : e (harrisRealSplitGenerator D C : B) d = wittConjugation hab (splitElement a b) := by
    change e ((e).symm (Pi.single d (wittConjugation hab (splitElement a b)))) d = _
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  have hsmul : wittConjugation hab (t • splitElement a b) = t • wittConjugation hab (splitElement a b) :=
    (wittConjugation hab).toLinearMap.map_smul_of_tower t _
  rw [hg, ← hsmul,
    ← NormedSpace.map_exp (wittConjugation hab)
      (wittConjugation hab).toLinearMap.continuous_of_finiteDimensional, AlgEquiv.symm_apply_apply,
    splitElement, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Pi.exp_def, Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_intCast,
    ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem harrisNormOneWittSplit_val (t : ℝ) :
    (S t).val = D.pointsExp C (t • harrisRealSplitGenerator D C) := by
  rw [harrisNormOneWittSplit, harrisNormOneWittLeviInclusion_val]
  simp only [Subgroup.coe_one, mul_one]
  change ((harrisRealLeviRetraction D C (harrisRealSplitPoint D C t) : P) : G) =
    (harrisRealSplitPoint D C t : G)
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [harrisRealLeviRetraction_value]
    apply (e).injective
    funext i
    by_cases hi : i = d
    · subst i
      apply (wittConjugation hab).symm.injective
      change W (harrisRealLeviProjection D C _) = W _
      rw [harrisRealLeviProjection_witt, show W ((harrisRealSplitPoint D C t : G).val.1 : B) =
        harrisBallWittDiagonal r t from wittMatrix_splitPoint D C t]
      ext i k
      by_cases hik : i = k <;> simp [leviMatrixProjection_apply, harrisBallWittDiagonal, hik]
    · exact harrisRealLeviProjection_other D C _ i hi
  · rfl

theorem harrisNormOneWittSplit_mem_unitary (t : ℝ) : S t ∈ normOneUnitary σ := by
  change multiplier σ (S t).val = 1
  rw [harrisNormOneWittSplit_val]
  exact harrisRealSplitExp_multiplier D C t

theorem continuous_harrisNormOneWittSplit : Continuous S :=
  (isEmbedding_harrisNormOneWittLeviInclusion D C).continuous.comp
    (continuous_ofAdd.prodMk continuous_const)

theorem harrisNormOneWittUnipotentInclusion_mem_unitary (n : N) : NInc n ∈ normOneUnitary σ := by
  change (n.val : G).val.2 = 1
  exact congrArg (fun z => z.2.1) n.property

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsModuleTopology ℝ B := ⟨rfl⟩
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B
private local instance : ContinuousSMul ℝ B := ModuleTopology.continuousSMul ℝ B

private local instance [Module.Finite ℚ A] : T2Space B :=
  (AlgebraInvolution.coordinateEquiv ℝ (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space

private local instance : IsTopologicalAddGroup (𝔫 : Type _) := by
  let e₀ : (𝔫 : Type _) →+ B :=
    { toFun := fun Y => (Y.val : B), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isTopologicalAddGroup e₀

private local instance : ContinuousSMul ℝ (𝔫 : Type _) :=
  inferInstanceAs (ContinuousSMul ℝ (𝔫).toSubmodule)

private local instance [Module.Finite ℚ A] : LocallyCompactSpace (𝔫 : Type _) :=
  LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _

private local instance : MeasurableSpace (𝔫 : Type _) := borel _
private local instance : BorelSpace (𝔫 : Type _) := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

/-- Horizontal and central coordinates on the real radical. -/
def harrisRealUnipotentCoordinates : N ≃ₜ V := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (X).symm.trans (harrisRealWittCoordinates D C).toContinuousLinearEquiv.toHomeomorph

local notation "cN" => harrisRealUnipotentCoordinates D C

theorem isAddHaarMeasure_map_harrisRealUnipotentCoordinates : ((μN).map cN).IsAddHaarMeasure := by
  let : Module.Finite ℚ A := D.finite_rat
  let μ : Measure (𝔫 : Type _) := addHaar
  let e₀ := (harrisRealWittCoordinates D C).toContinuousLinearEquiv
  change (Measure.map cN (μ.map X)).IsAddHaarMeasure
  rw [Measure.map_map (cN).continuous.measurable (X).continuous.measurable]
  have hcomp : (cN : N → V) ∘ (X : 𝔫 → N) = (fun Y : 𝔫 => e₀ Y) := by
    funext Y
    change e₀ ((X).symm (X Y)) = e₀ Y
    rw [Homeomorph.symm_apply_apply]
  rw [hcomp]
  exact e₀.isAddHaarMeasure_map μ

private theorem wittMatrix_exp_eq_one_of_weight_le (Y : 𝔫) (i k : Fin (r + 2))
    (hik : weight a b i ≤ weight a b k) :
    W (((X Y).val : G).val.1 : B) i k = (1 : Mat) i k := by
  let T := W (Y.val : B)
  have hT : T ∈ positive a b := ((mem_harrisRealWittPositive_iff D C Y.val).mp Y.property).1
  have hsq : (T ^ 2) i k = 0 := by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : weight a b i ≤ weight a b j
    · rw [mem_positive.mp hT i j hij, zero_mul]
    · rw [mem_positive.mp hT j k (by omega), mul_zero]
  rw [harrisRealWittEvaluation_unipotentExp, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply]
  change (1 : Mat) i k + T i k + (1 / 2 : ℝ) • (T ^ 2) i k = (1 : Mat) i k
  rw [mem_positive.mp hT i k hik, hsq, smul_zero, add_zero, add_zero]

theorem pointMatrices_radical_mul_split_last (n : N) (t : ℝ) :
    let c := cN n
    pointMatrices D C (NInc n * S t).val d b b =
      ((Real.exp t : ℂ) + (Real.exp (-t) : ℂ) -
        (Real.exp (-t) : ℂ) * (Complex.I * (c.2 : ℂ) - ((∑ i, Complex.normSq (c.1 i) : ℝ) : ℂ) / 4)) /
        2 := by
  obtain ⟨Y, rfl⟩ := (X).surjective n
  let T := W (((X Y).val : G).val.1 : B)
  let c := harrisRealWittCoordinates D C Y
  have hc : cN (X Y) = c := by
    change harrisRealWittCoordinates D C ((X).symm (X Y)) = _
    rw [Homeomorph.symm_apply_apply]
  have ha : T a a = 1 := (wittMatrix_exp_eq_one_of_weight_le D C Y a a le_rfl).trans
    (Matrix.one_apply_eq a)
  have hb : T b b = 1 := (wittMatrix_exp_eq_one_of_weight_le D C Y b b le_rfl).trans
    (Matrix.one_apply_eq b)
  have hba : T b a = 0 := by
    exact (wittMatrix_exp_eq_one_of_weight_le D C Y b a (by simp [weight, (hab).symm])).trans
      (Matrix.one_apply_ne (hab).symm)
  have hab' : T a b = Complex.I * (c.2 : ℂ) - ((∑ i, Complex.normSq (c.1 i) : ℝ) : ℂ) / 4 :=
    harrisRealWittEvaluation_unipotentExp_left_right D C Y
  dsimp only
  rw [hc]
  let g := (NInc (X Y) * S t).val
  have hmat : pointMatrices D C g d =
      wittConjugation hab (T * harrisBallWittDiagonal r t) := by
    change e (g.val.1 : B) d = _
    apply (wittConjugation hab).symm.injective
    change W (g.val.1 : B) = (wittConjugation hab).symm _
    rw [AlgEquiv.symm_apply_apply]
    change W ((((X Y).val : G).val.1 : B) * ((S t).val.val.1 : B)) = _
    rw [map_mul, harrisNormOneWittSplit_val, wittMatrix_splitPoint]
  change pointMatrices D C g d b b = _
  rw [hmat, wittConjugation_apply_right_right]
  simp only [harrisBallWittDiagonal, Matrix.mul_diagonal, ha, hb, hba, hab',
    weight_left, weight_right hab, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
    one_mul, zero_mul, sub_zero, mul_comm _ (Real.exp (-t) : ℂ)]
  ring

private theorem squared_norm_le_sum_normSq (w : Mid → ℂ) :
    ‖w‖ ^ 2 ≤ ∑ i, Complex.normSq (w i) := by
  let Q : ℝ := ∑ i, Complex.normSq (w i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have h : ‖w‖ ≤ Real.sqrt Q := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [← Real.sqrt_sq (norm_nonneg (w i)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j))
      (Finset.mem_univ i))
  calc
    ‖w‖ ^ 2 ≤ (Real.sqrt Q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Q := Real.sq_sqrt hQ

theorem exp_abs_mul_radicalGauge_le_norm_last (n : N) (t : ℝ) :
    Real.exp |t| * wittRadicalGauge (wittRadicalDilation (max t 0) (cN n)) ≤
      16 * ‖pointMatrices D C (NInc n * S t).val d b b‖ := by
  let m := pointMatrices D C (NInc n * S t).val d b b
  let c := cN n
  let e₁ := Real.exp t
  let e₂ := Real.exp (-t)
  have hm := pointMatrices_radical_mul_split_last D C n t
  change m = ((e₁ : ℂ) + (e₂ : ℂ) -
    (e₂ : ℂ) * (Complex.I * (c.2 : ℂ) - ((∑ i, Complex.normSq (c.1 i) : ℝ) : ℂ) / 4)) / 2 at hm
  have hre : 2 * m.re = Real.exp t + Real.exp (-t) +
      Real.exp (-t) * (∑ i, Complex.normSq (c.1 i)) / 4 := by
    rw [hm]
    change 2 * (_ : ℝ) = e₁ + e₂ + e₂ * (∑ i, Complex.normSq (c.1 i)) / 4
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him : 2 * m.im = -Real.exp (-t) * c.2 := by
    rw [hm]
    change 2 * (_ : ℝ) = -e₂ * c.2
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hE : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos ht]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have heq : Real.exp |t| * Real.exp (-(2 * max t 0)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left ht]
      ring
    · rw [abs_of_nonpos ht, max_eq_right ht]
      ring
  have hg : Real.exp |t| * wittRadicalGauge (wittRadicalDilation (max t 0) c) =
      Real.exp |t| + Real.exp (-t) * ‖c.1‖ ^ 2 + Real.exp (-t) * |c.2| := by
    simp only [wittRadicalGauge, wittRadicalDilation, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * -max t 0 = -(2 * max t 0) by ring, mul_add, mul_add, mul_one,
      ← mul_assoc, ← mul_assoc, heq]
  have hw := mul_le_mul_of_nonneg_left (squared_norm_le_sum_normSq c.1) (Real.exp_nonneg (-t))
  have hu : Real.exp (-t) * |c.2| ≤ 2 * ‖m‖ := by
    have h := congrArg abs him
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_neg,
      abs_of_pos (Real.exp_pos _)] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
  change Real.exp |t| * wittRadicalGauge (wittRadicalDilation (max t 0) c) ≤ 16 * ‖m‖
  rw [hg]
  linarith [Complex.re_le_norm m, norm_nonneg m, Real.exp_nonneg t, Real.exp_nonneg (-t)]

local notation "ρ" => ((r + 1 : ℕ) : ℝ)

/-- The power weight on the unipotent radical with separate quadratic and
linear coordinate growth. -/
def harrisWittRadicalPowerWeight (p s : ℝ) (n : N) : ℝ :=
  wittRadicalGauge (wittRadicalDilation s (cN n)) ^ (-p)

theorem continuous_harrisWittRadicalPowerWeight (p s : ℝ) :
    Continuous (harrisWittRadicalPowerWeight D C p s) := by
  have h := continuous_wittRadicalGauge.comp ((continuous_wittRadicalDilation s).comp (cN).continuous)
  exact h.rpow_const (fun _ => Or.inl (zero_lt_one.trans_le (one_le_wittRadicalGauge _)).ne')

theorem integrable_harrisWittRadicalPowerWeight {p : ℝ} (hp : ρ < p) (s : ℝ) :
    Integrable (harrisWittRadicalPowerWeight D C p s) μN := by
  let ν := (μN).map cN
  let : ν.IsAddHaarMeasure := isAddHaarMeasure_map_harrisRealUnipotentCoordinates D C
  have hr' : (Fintype.card Mid : ℝ) + 1 = ρ := by
    exact_mod_cast card_middle_add_one hab
  let f (z : V) := wittRadicalGauge z ^ (-p)
  have hf : Continuous f := continuous_wittRadicalGauge.rpow_const
    (fun _ => Or.inl (zero_lt_one.trans_le (one_le_wittRadicalGauge _)).ne')
  let φ := wittRadicalDilation (ι := Mid) s
  have hφ : Continuous φ := continuous_wittRadicalDilation s
  have hi := integrable_wittRadicalGauge ν (hr'.symm ▸ hp)
  have hm : Integrable f (ν.map φ) := by
    rw [map_wittRadicalDilation]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have hiφ := (integrable_map_measure hf.aestronglyMeasurable hφ.measurable.aemeasurable).mp hm
  exact (integrable_map_measure (hf.comp hφ).aestronglyMeasurable
    (cN).continuous.measurable.aemeasurable).mp hiφ

theorem integral_harrisWittRadicalPowerWeight (p s : ℝ) :
    ∫ n, harrisWittRadicalPowerWeight D C p s n ∂μN =
      Real.exp (2 * ρ * s) * ∫ n, harrisWittRadicalPowerWeight D C p 0 n ∂μN := by
  let ν := (μN).map cN
  let : ν.IsAddHaarMeasure := isAddHaarMeasure_map_harrisRealUnipotentCoordinates D C
  have hr' : (Fintype.card Mid : ℝ) + 1 = ρ := by
    exact_mod_cast card_middle_add_one hab
  let f (z : V) := wittRadicalGauge z ^ (-p)
  have hf : Continuous f := continuous_wittRadicalGauge.rpow_const
    (fun _ => Or.inl (zero_lt_one.trans_le (one_le_wittRadicalGauge _)).ne')
  let φ := wittRadicalDilation (ι := Mid) s
  have hφ : Continuous φ := continuous_wittRadicalDilation s
  have hmap : ν.map φ = ENNReal.ofReal (Real.exp (2 * ρ * s)) • ν := by rw [map_wittRadicalDilation, hr']
  have h₀ (n : N) : harrisWittRadicalPowerWeight D C p 0 n = f (cN n) := by
    simp [harrisWittRadicalPowerWeight, wittRadicalDilation, f]
  change ∫ n, (f ∘ φ) (cN n) ∂μN = _
  simp only [h₀]
  calc
    _ = ∫ z, (f ∘ φ) z ∂ν :=
      (integral_map (cN).continuous.measurable.aemeasurable (hf.comp hφ).aestronglyMeasurable).symm
    _ = ∫ z, f z ∂(ν.map φ) :=
      (integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
      rw [show ν = (μN).map cN from rfl,
        integral_map (cN).continuous.measurable.aemeasurable hf.aestronglyMeasurable]

/-- After split normalization the radical integral of a last-entry power has
exponential decay along both halves of the split line. -/
theorem exists_normalized_integral_radical_last_pow_bound {p : ℝ} (hp : ρ < p) :
    ∃ L ≥ (0 : ℝ), ∀ t : ℝ,
      let f (n : N) := ‖pointMatrices D C (NInc n * S t).val d b b‖ ^ (-p)
      Integrable f μN ∧ Real.exp (-ρ * t) * (∫ n, f n ∂μN) ≤ L * Real.exp (-(p - ρ) * |t|) := by
  let : Module.Finite ℚ A := D.finite_rat
  let I₀ := ∫ n, harrisWittRadicalPowerWeight D C p 0 n ∂μN
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun n =>
    Real.rpow_nonneg (zero_le_one.trans (one_le_wittRadicalGauge (wittRadicalDilation 0 (cN n)))) _
  have hp₀ : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
  refine ⟨(16 : ℝ) ^ p * I₀, mul_nonneg (Real.rpow_nonneg (by norm_num) _) hI₀, fun t => ?_⟩
  let Wₜ := harrisWittRadicalPowerWeight D C p (max t 0)
  let f (n : N) := ‖pointMatrices D C (NInc n * S t).val d b b‖ ^ (-p)
  let cₜ := (16 : ℝ) ^ p * Real.exp (-p * |t|)
  have hpos (n : N) : 0 < ‖pointMatrices D C (NInc n * S t).val d b b‖ := by
    have h := (mul_pos (Real.exp_pos |t|) (zero_lt_one.trans_le
      (one_le_wittRadicalGauge (wittRadicalDilation (max t 0) (cN n))))).trans_le
        (exp_abs_mul_radicalGauge_le_norm_last D C n t)
    exact pos_of_mul_pos_right h (by norm_num)
  have hf : Continuous f := by
    have hc₀ : Continuous fun n : N => pointMatrices D C (NInc n * S t).val d :=
      (continuous_apply d).comp ((continuous_pointMatrices D C).comp (continuous_subtype_val.comp
        ((isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.mul continuous_const)))
    have hc : Continuous fun n : N => pointMatrices D C (NInc n * S t).val d b b :=
      (continuous_apply b).comp ((continuous_apply b).comp hc₀)
    exact hc.norm.rpow_const fun n => Or.inl (hpos n).ne'
  have hle (n : N) : f n ≤ cₜ * Wₜ n := by
    let R := wittRadicalGauge (wittRadicalDilation (max t 0) (cN n))
    let q := ‖pointMatrices D C (NInc n * S t).val d b b‖
    have hR : 0 < R := zero_lt_one.trans_le (one_le_wittRadicalGauge _)
    have hq : 0 < q := hpos n
    have hlower : (Real.exp |t| * R) / 16 ≤ q :=
      (div_le_iff₀ (by norm_num)).mpr ((exp_abs_mul_radicalGauge_le_norm_last D C n t).trans_eq (mul_comm _ _))
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hlower (neg_nonpos.mpr hp₀)
    change f n ≤ (16 : ℝ) ^ p * Real.exp (-p * |t|) * R ^ (-p)
    refine h.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (Real.exp_pos _).le hR.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_inv_eq_mul, ← Real.exp_mul]
    rw [mul_comm |t|]
    ring
  have hmajor := (integrable_harrisWittRadicalPowerWeight D C hp (max t 0)).const_mul cₜ
  have hi : Integrable f μN := hmajor.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos n).le _)]
    exact hle n)
  refine ⟨hi, ?_⟩
  change Real.exp (-ρ * t) * (∫ n, f n ∂μN) ≤ _
  have h := integral_mono hi hmajor hle
  rw [integral_const_mul, integral_harrisWittRadicalPowerWeight] at h
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  have ht : 2 * max t 0 - t = |t| := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring
  change Real.exp (-ρ * t) * (((16 : ℝ) ^ p * Real.exp (-p * |t|)) *
    (Real.exp (2 * ρ * max t 0) * I₀)) = _
  calc
    _ = ((16 : ℝ) ^ p * I₀) *
        (Real.exp (-ρ * t) * Real.exp (-p * |t|) * Real.exp (2 * ρ * max t 0)) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      linear_combination ρ * ht

end Langlands.Shimura.KottwitzReal
