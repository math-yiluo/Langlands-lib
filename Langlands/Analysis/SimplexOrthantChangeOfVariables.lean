import Langlands.Analysis.AffineOrthantPowerIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The fractional change of variables from an orthant to a simplex -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {n : ℕ}

local notation "X" => (Fin n → ℝ)

/-- The open standard simplex, in coordinates with positive entries and sum below one. -/
def openAffineSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ (∑ i, y i) < 1}

private def openOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ => Ioi (0 : ℝ)

/-- Divide the coordinates in the positive orthant by one plus their sum. -/
def orthantToAffineSimplex (x : X) : X :=
  (1 + ∑ i, x i)⁻¹ • x

/-- Divide simplex coordinates by one minus their sum. -/
def affineSimplexToOrthant (y : X) : X :=
  (1 - ∑ i, y i)⁻¹ • y

private theorem affineSimplex_complement_sum (x : X) (hx : x ∈ openOrthant n) :
    1 - ∑ i, orthantToAffineSimplex x i = (1 + ∑ i, x i)⁻¹ := by
  have hp : 0 < 1 + ∑ i, x i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  simp only [orthantToAffineSimplex, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  field_simp [hp.ne']
  ring

private theorem orthantToAffineSimplex_mapsTo :
    MapsTo (orthantToAffineSimplex (n := n)) (openOrthant n) (openAffineSimplex n) := by
  intro x hx
  have hp : 0 < 1 + ∑ i, x i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  refine ⟨fun i => mul_pos (inv_pos.mpr hp) (hx i (mem_univ i)), sub_pos.mp ?_⟩
  rw [affineSimplex_complement_sum x hx]
  exact inv_pos.mpr hp

private theorem affineSimplex_left_inverse : LeftInvOn (affineSimplexToOrthant (n := n))
    orthantToAffineSimplex (openOrthant n) := by
  intro x hx
  have hp : 0 < 1 + ∑ i, x i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  unfold affineSimplexToOrthant
  rw [affineSimplex_complement_sum x hx, orthantToAffineSimplex, inv_inv, smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]

private theorem orthantToAffineSimplex_image :
    orthantToAffineSimplex '' openOrthant n = openAffineSimplex n := by
  apply subset_antisymm orthantToAffineSimplex_mapsTo.image_subset
  rintro y ⟨hy, hsum⟩
  let a := 1 - ∑ i, y i
  have ha : 0 < a := sub_pos.mpr hsum
  let x := affineSimplexToOrthant y
  have hx : x ∈ openOrthant n := fun i _ => mul_pos (inv_pos.mpr ha) (hy i)
  refine ⟨x, hx, ?_⟩
  have heq : 1 + ∑ i, x i = a⁻¹ := by
    change 1 + ∑ i, a⁻¹ * y i = a⁻¹
    rw [← Finset.mul_sum]
    field_simp [ha.ne']
    dsimp [a]
    ring
  rw [orthantToAffineSimplex, heq, inv_inv]
  change a • (a⁻¹ • y) = _
  rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

private def coordinateSum : X →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj i

private theorem coordinateSum_apply (x : X) : coordinateSum x = ∑ i, x i := by
  simp [coordinateSum]

private def orthantToAffineSimplexDerivative (x : X) : X →L[ℝ] X :=
  let c := (1 + ∑ i, x i)⁻¹
  c • ContinuousLinearMap.id ℝ X - c ^ 2 • coordinateSum.smulRight x

private theorem hasFDerivAt_orthantToAffineSimplex (x : X) (hx : x ∈ openOrthant n) :
    HasFDerivAt orthantToAffineSimplex (orthantToAffineSimplexDerivative x) x := by
  let a := 1 + ∑ i, x i
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  have hsum : HasFDerivAt (fun y : X => 1 + ∑ i, y i) coordinateSum x := by
    simpa only [coordinateSum_apply] using (coordinateSum (n := n)).hasFDerivAt.const_add 1
  have hinv : HasFDerivAt (fun y : X => (1 + ∑ i, y i)⁻¹) (-(a⁻¹ ^ 2) • coordinateSum) x := by
    have h := (hasDerivAt_inv ha.ne').hasFDerivAt.comp x hsum
    have heq : -(a⁻¹ ^ 2) • (coordinateSum (n := n)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-(a ^ 2)⁻¹)).comp coordinateSum := by
      ext y
      change -(a⁻¹ ^ 2) * coordinateSum y = coordinateSum y * (-(a ^ 2)⁻¹)
      rw [inv_pow, mul_comm]
    rw [heq]
    exact h
  have h := hinv.smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y : X => (1 + ∑ i, y i)⁻¹ • y) _ x
  have heq : orthantToAffineSimplexDerivative x =
      a⁻¹ • ContinuousLinearMap.id ℝ X + (-(a⁻¹ ^ 2) • coordinateSum).smulRight x := by
    ext y i
    change a⁻¹ * y i - a⁻¹ ^ 2 * (coordinateSum y * x i) =
      a⁻¹ * y i + (-(a⁻¹ ^ 2) * coordinateSum y) * x i
    ring
  rw [heq]
  exact h

private theorem det_orthantToAffineSimplexDerivative (x : X) (hx : x ∈ openOrthant n) :
    (orthantToAffineSimplexDerivative x).det = (1 + ∑ i, x i)⁻¹ ^ (n + 1) := by
  let a := 1 + ∑ i, x i
  let c := a⁻¹
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  let L := (orthantToAffineSimplexDerivative x).toLinearMap
  let M := Matrix.replicateCol Unit (fun i => -c * x i) *
    Matrix.replicateRow Unit (fun _ : Fin n => (1 : ℝ))
  have hmat : LinearMap.toMatrix' L = c • (1 + M) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    simp only [L, orthantToAffineSimplexDerivative, Matrix.smul_apply, Matrix.add_apply, M,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.one_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, coordinateSum_apply, Finset.sum_pi_single',
      Finset.mem_univ, ite_true, one_smul, smul_eq_mul, mul_one]
    change c * (Pi.single j 1 : Fin n → ℝ) i - c ^ 2 * x i =
      c * ((if i = j then 1 else 0) + -c * x i)
    rw [Pi.single_apply]
    ring
  have hrow : 1 + ∑ i, -c * x i = c := by
    rw [← Finset.mul_sum]
    dsimp only [c]
    field_simp [ha.ne']
    dsimp [a]
    ring
  change LinearMap.det L = c ^ (n + 1)
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Fintype.card_fin, dotProduct]
  simp only [one_mul, hrow, pow_succ]

/-- The density `(1 - ∑ y i) ^ (-(n+1))` on the open simplex pulls back to
Lebesgue measure on the positive orthant under the fractional coordinate map. -/
def SimplexOrthantChangeOfVariablesStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞),
    (∫⁻ y in openAffineSimplex n, ENNReal.ofReal ((1 - ∑ i, y i)⁻¹ ^ (n + 1)) *
      f (affineSimplexToOrthant y)) = ∫⁻ x, f x ∂positiveOrthantMeasure n

theorem simplexOrthantChangeOfVariables : SimplexOrthantChangeOfVariablesStatement := by
  intro n f
  have hs : MeasurableSet (openOrthant n) := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  rw [← orthantToAffineSimplex_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx => (hasFDerivAt_orthantToAffineSimplex x hx).hasFDerivWithinAt)
    affineSimplex_left_inverse.injOn]
  rw [positiveOrthantMeasure, ← Measure.restrict_pi_pi (fun _ : Fin n => volume), ← volume_pi]
  apply setLIntegral_congr_fun hs
  intro x hx
  have ha : 0 < 1 + ∑ i, x i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hx i (mem_univ i)).le)
  dsimp only
  rw [det_orthantToAffineSimplexDerivative x hx, affineSimplex_complement_sum x hx,
    affineSimplex_left_inverse hx, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _),
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _),
    inv_inv, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, ENNReal.ofReal_one, one_mul]

end Langlands.Analysis
