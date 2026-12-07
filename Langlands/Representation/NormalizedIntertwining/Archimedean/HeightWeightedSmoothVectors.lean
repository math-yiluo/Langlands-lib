import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Archimedean.HeightWeightedRightTranslation
import Langlands.Representation.Archimedean.SmoothHilbert
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Height-weighted smooth vectors for `GL_n(ℝ)` and `GL_n(ℂ)`

A smooth function `W` on `GL_n(F)`, `F = ℝ` or `ℂ`, all of whose iterated right derivatives are
bounded by constants times `unitHeight ^ N`, becomes after division by `unitHeight ^ (N + 1)` a
smooth vector of the height-weighted right translation representation on continuous functions
vanishing at infinity, and the Banach Lie derivatives of this vector are the weighted right
derivatives of `W`. See the paired Markdown.
-/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear
open Filter Set Topology
open scoped Manifold ContDiff Matrix.Norms.Operator ZeroAtInfty NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.HeightWeightedSmoothVectors

variable {F : Type} [RCLike F] {n N : ℕ}

local notation "G" => Langlands.GeneralLinear n F
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "E" => (Langlands.GeneralLinear n F →C₀ ℂ)
local notation "𝓘G" => matrixModel F n
local notation "R" => HeightWeightedRightTranslation.representation (A := Matrix (Fin n) (Fin n) F) (N + 1)

private theorem height_pos (g : G) : 0 < unitHeight g :=
  zero_lt_one.trans_le (one_le_unitHeight g)

private theorem norm_entry_le_opNorm (A : M) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  change (‖A i j‖₊ : ℝ) ≤ _
  apply NNReal.coe_le_coe.mpr
  exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))

/-- A smooth function on `GL_n(F)` whose every iterated right derivative is bounded by a
constant times `unitHeight ^ N`, with a constant depending on the word. -/
def HasHeightDerivativeBound (F : Type) [RCLike F] (n N : ℕ)
    (W : Langlands.GeneralLinear n F → ℂ) : Prop :=
  ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ W ∧
    ∀ Xs : List (Matrix (Fin n) (Fin n) F),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖iteratedRightDerivative F Xs W g‖ ≤ C * unitHeight g ^ N

/-- The same height exponent controls every derivative of a right derivative. -/
theorem hasHeightDerivativeBound_rightDerivative {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) (X : M) :
    HasHeightDerivativeBound F n N (rightDerivative 𝓘G X W) := by
  refine ⟨contMDiff_rightDerivative hW.1 X, fun Xs => ?_⟩
  simpa only [iteratedRightDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
    hW.2 (Xs ++ [X])

private def weight (N : ℕ) (x : G) : ℝ := (unitHeight x ^ (N + 1))⁻¹

private theorem weight_pos (N : ℕ) (x : G) : 0 < weight N x :=
  inv_pos.mpr (pow_pos (height_pos x) _)

private theorem continuous_weight (N : ℕ) : Continuous (weight (F := F) (n := n) N) :=
  (continuous_unitHeight.pow _).inv₀ (fun x => (pow_pos (height_pos x) _).ne')

private theorem tendsto_weighted_of_bound {W : G → ℂ} {C : ℝ}
    (hC : ∀ x, ‖W x‖ ≤ C * unitHeight x ^ N) :
    Tendsto (fun x => weight N x • W x) (cocompact G) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let B := max 1 (C / ε)
  have hB : IsCompact {x : G | unitHeight x ≤ B} := isCompact_unitHeight_sublevel (le_max_left _ _)
  filter_upwards [hB.compl_mem_cocompact] with x hx
  have hxB : B < unitHeight x := lt_of_not_ge hx
  have hH := height_pos x
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (weight_pos N x).le]
  calc
    _ ≤ weight N x * (C * unitHeight x ^ N) :=
      mul_le_mul_of_nonneg_left (hC x) (weight_pos N x).le
    _ = C / unitHeight x := by
      unfold weight
      rw [pow_succ]
      field_simp [hH.ne', pow_ne_zero N hH.ne']
    _ < ε := by
      apply (div_lt_iff₀ hH).mpr
      have h := (le_max_right (1 : ℝ) (C / ε)).trans_lt hxB
      rw [div_lt_iff₀ hε, mul_comm] at h
      exact h

/-- The function `W / unitHeight ^ (N + 1)`, a continuous function vanishing at infinity. -/
def weightedVector {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W) : E where
  toFun x := weight N x • W x
  continuous_toFun := (continuous_weight N).smul hW.1.continuous
  zero_at_infty' := by
    obtain ⟨C, _, hC⟩ := hW.2 []
    exact tendsto_weighted_of_bound hC

@[simp] theorem weightedVector_apply {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W)
    (x : G) : weightedVector hW x = (unitHeight x ^ (N + 1))⁻¹ • W x := rfl

theorem weightedVector_congr {W₁ W₂ : G → ℂ} (hW₁ : HasHeightDerivativeBound F n N W₁)
    (hW₂ : HasHeightDerivativeBound F n N W₂) (h : W₁ = W₂) :
    weightedVector hW₁ = weightedVector hW₂ := by
  subst h
  rfl

private theorem representation_weighted_apply {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) (g x : G) :
    R g (weightedVector hW) x = weight N x • W (x * g) := by
  rw [HeightWeightedRightTranslation.representation_apply, weightedVector_apply, ← mul_smul]
  congr 1
  unfold weight
  rw [div_pow]
  field_simp [pow_ne_zero (N + 1) (height_pos x).ne', pow_ne_zero (N + 1) (height_pos (x * g)).ne']

/-- Evaluation of a right translate undoes the change of height weight. -/
theorem translate_weightedVector_apply {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W)
    (g x : G) : R g (weightedVector hW) x = (unitHeight x ^ (N + 1))⁻¹ • W (x * g) :=
  representation_weighted_apply hW g x

private def pointEval (x : G) : E →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => v x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      change ‖v.toBCF x‖ ≤ 1 * ‖v.toBCF‖
      rw [one_mul]
      exact v.toBCF.norm_coe_le_norm x)

private theorem norm_pointEval_le (x : G) : ‖pointEval x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by
      change ‖v.toBCF x‖ ≤ 1 * ‖v.toBCF‖
      rw [one_mul]
      exact v.toBCF.norm_coe_le_norm x)

private theorem hasFDerivAt_of_pointEval {f : M → E} {D : M → M →L[ℝ] E}
    {s : Set M} (hs : IsOpen s) {y : M} (hy : y ∈ s) (hD : ContinuousOn D s)
    (hf : ∀ z ∈ s, ∀ x : G, HasFDerivAt (fun w => f w x) ((pointEval x).comp (D z)) z) :
    HasFDerivAt f (D y) y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsNear : ∀ᶠ z in 𝓝 y, z ∈ s := hs.mem_nhds hy
  have hSmall : ∀ᶠ L in 𝓝 (D y), ‖L - D y‖ < ε := eventually_norm_sub_lt (D y) hε
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ s ∧ ‖D z - D y‖ < ε :=
    hsNear.and ((hD.continuousAt (hs.mem_nhds hy)).tendsto.eventually hSmall)
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
  change ‖(f z - f y - D y (z - y)).toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  let L := pointEval x
  let v (q : M) := f q x - L (D y q)
  have hderiv (q : M) (hq : q ∈ Metric.ball y δ) :
      HasFDerivWithinAt v (L.comp (D q - D y)) (Metric.ball y δ) q := by
    have h := ((hf q (hBall q hq).1 x).sub (L.comp (D y)).hasFDerivAt).hasFDerivWithinAt
      (s := Metric.ball y δ)
    change HasFDerivWithinAt ((fun w => f w x) - ⇑((pointEval x).comp (D y)))
      ((pointEval x).comp (D q - D y)) (Metric.ball y δ) q
    rw [ContinuousLinearMap.comp_sub]
    exact h
  have hb (q : M) (hq : q ∈ Metric.ball y δ) : ‖L.comp (D q - D y)‖ ≤ ε :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_pointEval_le x) (hBall q hq).2.le
        (ContinuousLinearMap.opNorm_nonneg (D q - D y)) zero_le_one).trans_eq (one_mul _))
  have hm := (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hb (Metric.mem_ball_self hδ) hz
  change ‖f z x - f y x - (D y (z - y)) x‖ ≤ _
  convert hm using 1
  congr 1
  change f z x - f y x - L (D y (z - y)) = v z - v y
  simp only [v, map_sub]
  abel

open Classical in
private def unitLift (A : M) : G := if h : IsUnit A then h.unit else 1

private theorem unitLift_val (g : G) : unitLift g.val = g := by
  simp [unitLift, g.isUnit]

private theorem unitLift_val_of_isUnit {A : M} (hA : IsUnit A) : (unitLift A).val = A := by
  simp [unitLift, hA]

private theorem contMDiffOn_unitLift :
    ContMDiffOn 𝓘(ℝ, M) 𝓘G ∞ (unitLift (F := F) (n := n)) {A | IsUnit A} := by
  have hemb : IsOpenEmbedding (Units.val : G → M) := Units.isOpenEmbedding_val
  have h := contMDiffOn_isOpenEmbedding_symm (I := 𝓘G) (n := ∞) hemb
  rw [range_val_eq_setOf_isUnit] at h
  apply h.congr
  intro A hA
  obtain ⟨g, rfl⟩ := hA
  rw [unitLift_val, hemb.toOpenPartialHomeomorph_left_inv]

private theorem contDiffOn_inverseMatrix : ContDiffOn ℝ ∞
    (fun A : M => ((unitLift A)⁻¹).val) {A | IsUnit A} := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (Units.contMDiff_val.comp (contMDiff_inv 𝓘G ∞)).comp_contMDiffOn contMDiffOn_unitLift

/-! ### Real coordinates on `𝔤𝔩_n(F)` -/

/-- The entry `A i j` as a continuous real-linear map. -/
private def entry (i j : Fin n) : M →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      rw [one_mul]
      exact norm_entry_le_opNorm A i j)

/-- The real coordinates `Re A_pq` (`s = 0`) and `Im A_pq` (`s = 1`). -/
private def coordinate (b : Fin n × Fin n × Fin 2) : M →L[ℝ] ℝ :=
  (if b.2.2 = 0 then RCLike.reCLM else RCLike.imCLM).comp (entry b.1 b.2.1)

/-- The matrices `E_pq` (`s = 0`) and `I • E_pq` (`s = 1`) dual to `coordinate`. -/
private def direction (b : Fin n × Fin n × Fin 2) : M :=
  Matrix.single b.1 b.2.1 (if b.2.2 = 0 then (1 : F) else RCLike.I)

private theorem sum_coordinate_direction (X : M) :
    (∑ b : Fin n × Fin n × Fin 2, coordinate b X • direction b) = X := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_two]
  simp only [direction, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  simp only [coordinate, ContinuousLinearMap.comp_apply, entry, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ite_true, one_ne_zero, ite_false,
    RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.real_smul_eq_coe_mul, mul_one]
  exact RCLike.re_add_im _

private def leftMultiplication : M →L[ℝ] M →L[ℝ] M :=
  ContinuousLinearMap.mul ℝ M

private theorem leftMultiplication_apply (A X : M) : leftMultiplication A X = A * X :=
  rfl

private def orbitInCoordinates {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W) (A : M) : E :=
  R (unitLift A) (weightedVector hW)

private def orbitDerivative {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W) (A : M) :
    M →L[ℝ] E :=
  ∑ b : Fin n × Fin n × Fin 2,
    ((coordinate b).comp (leftMultiplication (((unitLift A)⁻¹).val))).smulRight
      (orbitInCoordinates (hasHeightDerivativeBound_rightDerivative hW (direction b)) A)

private theorem orbitInCoordinates_eval_eqOn {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) (x : G) :
    EqOn (fun A => orbitInCoordinates hW A x)
      (fun A => weight N x • unitsExtension W (x.val * A)) {A : M | IsUnit A} := by
  intro A hA
  change R (unitLift A) (weightedVector hW) x = weight N x • unitsExtension W (x.val * A)
  rw [representation_weighted_apply,
    show x.val * A = (x * unitLift A).val by rw [Units.val_mul, unitLift_val_of_isUnit hA],
    unitsExtension_val]

private theorem hasFDerivAt_orbitInCoordinates_eval {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) {A : M} (hA : IsUnit A) (x : G) :
    HasFDerivAt (fun B => orbitInCoordinates hW B x)
      ((pointEval x).comp (orbitDerivative hW A)) A := by
  let g := unitLift A
  have hg : g.val = A := unitLift_val_of_isUnit hA
  let L := fderiv ℝ (unitsExtension W) (x.val * A)
  have hxA : IsUnit (x.val * A) := x.isUnit.mul hA
  have hd : HasFDerivAt (fun B => unitsExtension W (x.val * B))
      (L.comp (leftMultiplication x.val)) A :=
    (differentiableAt_unitsExtension hW.1 hxA).hasFDerivAt.comp A
      (leftMultiplication x.val).hasFDerivAt
  have hscale := hd.const_smul (weight N x)
  have hEq : (weight N x • (L.comp (leftMultiplication x.val))) =
      (pointEval x).comp (orbitDerivative hW A) := by
    apply ContinuousLinearMap.ext
    intro X
    let B := (g⁻¹).val * X
    have hTranslate (b : Fin n × Fin n × Fin 2) :
        pointEval x (R g (weightedVector (hasHeightDerivativeBound_rightDerivative hW
          (direction b)))) = weight N x • L ((x * g).val * direction b) := by
      change R g (weightedVector _) x = _
      rw [representation_weighted_apply, rightDerivative_eq_fderiv hW.1]
      simp only [L, Units.val_mul, hg]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, orbitDerivative,
      sum_apply, map_sum]
    change weight N x • L (x.val * X) = ∑ b : Fin n × Fin n × Fin 2,
      coordinate b B • pointEval x (R g (weightedVector (hasHeightDerivativeBound_rightDerivative hW
        (direction b))))
    simp only [hTranslate]
    calc
      _ = weight N x • L ((x * g).val * B) := by
        congr 2
        change x.val * X = (x * g).val * ((g⁻¹).val * X)
        rw [Units.val_mul, Matrix.mul_assoc x.val, ← Matrix.mul_assoc g.val, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Matrix.one_mul]
      _ = _ := by
        conv_lhs => rw [← sum_coordinate_direction B, Matrix.mul_sum, map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [Matrix.mul_smul, map_smul, smul_comm (weight N x) (coordinate b B)]
  rw [hEq] at hscale
  apply hscale.congr_of_eventuallyEq
  filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds hA] with B hB
  exact orbitInCoordinates_eval_eqOn hW x hB

set_option maxHeartbeats 600000 in
private theorem contDiffOn_orbitDerivative_nat (m : ℕ) {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W)
    (hOrb : ∀ {V : G → ℂ} (hV : HasHeightDerivativeBound F n N V),
      ContDiffOn ℝ m (orbitInCoordinates hV) {A : M | IsUnit A}) :
    ContDiffOn ℝ m (orbitDerivative hW) {A : M | IsUnit A} := by
  unfold orbitDerivative
  apply ContDiffOn.sum
  intro b _
  have h1 : ContDiffOn ℝ m (fun A : M => ((unitLift A)⁻¹ : G).val) {A : M | IsUnit A} :=
    contDiffOn_inverseMatrix.of_le (by exact_mod_cast le_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞)
  have h2 : ContDiffOn ℝ m (fun A : M => leftMultiplication ((unitLift A)⁻¹ : G).val)
      {A : M | IsUnit A} :=
    (ContinuousLinearMap.mul ℝ M).contDiff.comp_contDiffOn h1
  have hL : ContDiffOn ℝ m
      (fun A : M => (coordinate b).comp (leftMultiplication ((unitLift A)⁻¹ : G).val))
      {A : M | IsUnit A} :=
    contDiffOn_const.clm_comp h2
  exact hL.smulRight (hOrb (hasHeightDerivativeBound_rightDerivative hW (direction b)))

set_option maxHeartbeats 600000 in
private theorem contDiffOn_orbitInCoordinates_nat (m : ℕ) :
    ∀ {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W),
      ContDiffOn ℝ m (orbitInCoordinates hW) {A : M | IsUnit A} := by
  induction m with
  | zero =>
    intro W hW
    rw [Nat.cast_zero, contDiffOn_zero]
    have ht := HeightWeightedRightTranslation.continuous_orbit (A := M) (N + 1)
      (weightedVector hW)
    exact ht.comp_continuousOn contMDiffOn_unitLift.continuousOn
  | succ m ih =>
    intro W hW
    have hD := contDiffOn_orbitDerivative_nat m hW ih
    have hF (A : M) (hA : IsUnit A) :
        HasFDerivAt (orbitInCoordinates hW) (orbitDerivative hW A) A :=
      hasFDerivAt_of_pointEval isOpen_setOf_isUnit_matrix hA hD.continuousOn
        (fun _ hB x => hasFDerivAt_orbitInCoordinates_eval hW hB x)
    simp only [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      isOpen_setOf_isUnit_matrix.uniqueDiffOn).2
    exact ⟨by simp, orbitDerivative hW, hD, fun A hA => (hF A hA).hasFDerivWithinAt⟩

/-- The orbit map of a weighted function is smooth in the Banach norm. -/
theorem weightedVector_isSmooth {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W) :
    Langlands.Archimedean.IsSmoothVector 𝓘G R (weightedVector hW) := by
  have hf : ContDiffOn ℝ ∞ (orbitInCoordinates hW) {A : M | IsUnit A} :=
    contDiffOn_infty.2 fun m => contDiffOn_orbitInCoordinates_nat m hW
  have hm := (contMDiffOn_iff_contDiffOn.mpr hf).comp_contMDiff Units.contMDiff_val
    (fun g : G => Units.isUnit g)
  change ContMDiff 𝓘G 𝓘(ℝ, E) ∞ (fun g => R g (weightedVector hW))
  apply hm.congr
  intro g
  change R g (weightedVector hW) = R (unitLift g.val) (weightedVector hW)
  rw [unitLift_val]

private theorem lieDerivative_eq_orbitDerivative {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) (X : M) :
    Langlands.Archimedean.lieDerivative 𝓘G R X (weightedVector hW) = orbitDerivative hW (1 : M) X := by
  have h₁ : IsUnit (1 : M) := isUnit_one
  have hd := hasFDerivAt_of_pointEval isOpen_setOf_isUnit_matrix h₁
    (contDiffOn_orbitDerivative_nat 0 hW (contDiffOn_orbitInCoordinates_nat 0)).continuousOn
    (fun _ hA x => hasFDerivAt_orbitInCoordinates_eval hW hA x)
  have hcomp := mfderiv_comp (1 : G) hd.differentiableAt.mdifferentiableAt
    ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_units_val, ContinuousLinearMap.comp_id, mfderiv_eq_fderiv] at hcomp
  erw [hd.fderiv] at hcomp
  have hfun : orbitMap R (weightedVector hW) = orbitInCoordinates hW ∘ (Units.val : G → M) := by
    funext g
    change R g (weightedVector hW) = R (unitLift g.val) (weightedVector hW)
    rw [unitLift_val]
  unfold lieDerivative
  rw [hfun, hcomp]
  rfl

/-- The Banach Lie derivative of a weighted vector is the weighted right derivative. -/
theorem lieDerivative_weightedVector {W : G → ℂ} (hW : HasHeightDerivativeBound F n N W)
    (X : M) :
    Langlands.Archimedean.lieDerivative 𝓘G R X (weightedVector hW) =
      weightedVector (hasHeightDerivativeBound_rightDerivative hW X) := by
  rw [lieDerivative_eq_orbitDerivative]
  ext x
  change ((pointEval x).comp (orbitDerivative hW (1 : M))) X =
    weight N x • rightDerivative 𝓘G X W x
  rw [rightDerivative_eq_fderiv_mul_left hW.1]
  let H (A : M) := unitsExtension W (x.val * A)
  have h := hasFDerivAt_orbitInCoordinates_eval hW (isUnit_one : IsUnit (1 : M)) x
  have hH : DifferentiableAt ℝ H 1 := differentiableAt_unitsExtension_mul_left hW.1 x
  have hh := hH.hasFDerivAt.const_smul (weight N x)
  have hSame : (fun A => orbitInCoordinates hW A x) =ᶠ[𝓝 (1 : M)] (weight N x • H) := by
    filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (isUnit_one : IsUnit (1 : M))] with A hA
    exact orbitInCoordinates_eval_eqOn hW x hA
  have hEq := h.unique (hh.congr_of_eventuallyEq hSame)
  exact congrArg (fun L : M →L[ℝ] ℂ => L X) hEq

end Langlands.NormalizedIntertwining.Archimedean.HeightWeightedSmoothVectors
