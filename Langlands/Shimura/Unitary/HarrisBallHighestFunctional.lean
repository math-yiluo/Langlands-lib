import Langlands.Shimura.Unitary.HarrisBallLieAtOrigin
import Langlands.Shimura.Unitary.HarrisBallDualLeviIrreducible

/-! # A highest-weight functional for the ball model -/

noncomputable section

open Matrix MeasureTheory MvPolynomial
open Langlands.Representation.GLHighestWeight

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "last" => Fin.last r
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "F" => EuclideanSpace ℂ (Fin dim)
local notation "τ" => ballLeviDualAction e s k
local notation "Q" => ballLeviDualUnitaryBasis e s k
local notation "w" => (fun j => algebraMap ℚ ℂ (hwVector (fun _ : Unit => e) j))

private instance : Nontrivial (EuclideanSpace ℂ (Fin (hwDim (fun _ : Unit => e)))) := by
  let : Nonempty (Fin (hwDim (fun _ : Unit => e))) := Fin.pos_iff_nonempty.mp (hwDim_pos _)
  infer_instance

/-- In the Euclidean coordinates, the functional from the highest vector of the dual fiber. -/
def ballLeviDualHighestFunctional : F →L[ℂ] ℂ :=
  (show F →ₗ[ℂ] ℂ from
    { toFun := fun v => w ⬝ᵥ (Q⁻¹ : Nˣ).val *ᵥ v.ofLp
      map_add' v v' := by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' c v := by simp [Matrix.mulVec_smul, dotProduct_smul] }).toContinuousLinearMap

private theorem ballLeviDualHighestFunctional_apply (v : F) :
    ballLeviDualHighestFunctional e s k v = w ⬝ᵥ (Q⁻¹ : Nˣ).val *ᵥ v.ofLp :=
  rfl

theorem ballLeviDualHighestFunctional_ne_zero : ballLeviDualHighestFunctional e s k ≠ 0 := by
  intro hf
  apply hwVector_map_ne_zero (L := ℂ) (fun _ : Unit => e)
  apply dotProduct_eq_zero
  intro v
  let x : F := WithLp.toLp 2 ((Q).val *ᵥ v)
  have h := DFunLike.congr_fun hf x
  rw [ballLeviDualHighestFunctional_apply] at h
  change w ⬝ᵥ (Q⁻¹ : Nˣ).val *ᵥ ((Q).val *ᵥ v) = 0 at h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h

private theorem highestFunctional_apply_inverse_block (g : Mˣ) (z : ℂˣ)
    (hg : g.val.BlockTriangular id) (t : Fin r → ℂˣ) (ht : ∀ i, g.val i i = (t i : ℂ))
    (v : F) :
    ballLeviDualHighestFunctional e s k
        ((τ).toFun (ballLevi (g⁻¹ : Mˣ).val (z⁻¹ : ℂˣ).val) v) =
      (((z ^ (-k) : ℂˣ) : ℂ) *
        ((∏ i, t i ^ ((hwWeight (fun _ : Unit => e) () i : ℤ) - s) : ℂˣ) : ℂ)) *
        ballLeviDualHighestFunctional e s k v := by
  rw [ballLeviDualHighestFunctional_apply, ballLeviDualAction_apply_block, ballLeviDualOperator_apply,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have hd : (ballLeviDualHighestWeightMatrix e s k (g⁻¹, z⁻¹)).val =
      (ballLeviHighestWeightMatrix e (-s) (-k) (g, z)).valᵀ := by
    change (((ballLeviHighestWeightMatrix e (-s) (-k) (g⁻¹, z⁻¹))⁻¹).val)ᵀ = _
    rw [← map_inv]
    rfl
  rw [hd, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
    ballLeviHighestWeightMatrix_mulVec_hwVector e (-s) (-k) g z hg
    t ht, dotProduct_smul, smul_eq_mul, ballLeviDualHighestFunctional_apply, dotProduct_comm w]
  simp only [sub_eq_add_neg]

private theorem hasDerivAt_exp_line (c : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const c).cexp
  simpa using h

private def expLineUnit (c : ℂ) (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((t : ℂ) * c)) (Complex.exp_ne_zero _)

private def upperCurveMatrix (Z : M) (t : ℝ) : M :=
  Matrix.of fun i j => if i = j then Complex.exp ((t : ℂ) * Z i j) else (t : ℂ) * Z i j

private theorem upperCurveMatrix_upper {Z : M} (hZ : Z.BlockTriangular id) (t : ℝ) :
    (upperCurveMatrix Z t).BlockTriangular id := by
  intro i j hij
  exact show (if i = j then Complex.exp ((t : ℂ) * Z i j) else (t : ℂ) * Z i j) = 0 by
    rw [ite_eq_right (ne_of_gt (show j < i from hij)), hZ hij, mul_zero]

private def upperCurveUnit (Z : M) (hZ : Z.BlockTriangular id) (t : ℝ) : Mˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_of_isUpperTriangular (upperCurveMatrix_upper hZ t)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp [upperCurveMatrix]))).unit

private theorem upperCurveUnit_val (Z : M) (hZ : Z.BlockTriangular id) (t : ℝ) :
    (upperCurveUnit Z hZ t).val = upperCurveMatrix Z t :=
  IsUnit.unit_spec _

private theorem upperCurveMatrix_zero (Z : M) : upperCurveMatrix Z 0 = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [upperCurveMatrix, Matrix.one_apply, hij]

private theorem hasDerivAt_upperCurveMatrix_entry (Z : M) (i j : Fin r) :
    HasDerivAt (fun t => upperCurveMatrix Z t i j) (Z i j) 0 := by
  by_cases hij : i = j
  · simpa only [upperCurveMatrix, Matrix.of_apply, ite_eq_left hij] using hasDerivAt_exp_line (Z i j)
  · simpa only [upperCurveMatrix, Matrix.of_apply, ite_eq_right hij, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const (Z i j)

open scoped Matrix.Norms.Operator in

private theorem hasDerivAt_inverse_entries {a : ℝ → A} {X : A}
    (h0 : a 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0) (i j : Fin (r + 1)) :
    HasDerivAt (fun t => (a t)⁻¹ i j) (-X i j) 0 := by
  let : CompleteSpace A := inferInstanceAs (CompleteSpace (Fin (r + 1) → Fin (r + 1) → ℂ))
  let B : (Fin (r + 1) → Fin (r + 1) → ℂ) →L[ℝ] A :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hdA : HasDerivAt a X 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd i))
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)).comp_hasDerivAt_of_eq 0 hdA
    (show (↑(1 : Aˣ) : A) = a 0 from h0.symm)
  simp only [Function.comp_def, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    inv_one, Units.val_one, one_mul, mul_one] at hi
  have hi' : HasDerivAt (fun t => (a t)⁻¹) (-X) 0 := by
    rw [show (fun t => (a t)⁻¹) = (fun t => Ring.inverse (a t)) from
      funext fun _ => Matrix.nonsing_inv_eq_ringInverse _]
    exact hi
  let B' : A →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact B'.hasFDerivAt.comp_hasDerivAt 0 hi'

private theorem hasDerivAt_block_entries {P : ℝ → M} {b : ℝ → ℂ} {X : A}
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (X i.castSucc j.castSucc) 0)
    (hb : HasDerivAt b (X last last) 0) (i j : Fin (r + 1)) :
    HasDerivAt (fun t => ballLevi (P t) (b t) i j) (ballLeviTangentAtOrigin X i j) 0 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [ballLeviTangentAtOrigin, ballLevi_last_last, ballLevi_castSucc_last,
      ballLevi_last_castSucc, ballLevi_castSucc_castSucc, Matrix.submatrix_apply]
  · exact hb
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hP _ _

private theorem ballLeviTangentAtOrigin_neg (X : A) :
    ballLeviTangentAtOrigin (-X) = -ballLeviTangentAtOrigin X := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [ballLeviTangentAtOrigin]

private theorem ballLevi_mem_complex (g : Mˣ) (z : ℂˣ) :
    ballLevi g.val z.val ∈ ballComplexLeviSet r := by
  let u := ballComplexLeviEquiv r (g, z)
  rw [← ballComplexLeviEquiv_val]
  exact ⟨u.val.isUnit, congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp u.property)⟩

private theorem exists_hasDerivAt_dualLevi (a : ℝ → A) (ha : ∀ t, a t ∈ ballComplexLeviSet r)
    (hd : ∀ i j, DifferentiableAt ℝ (fun t => a t i j) 0)
    (hi : ∀ i j, DifferentiableAt ℝ (fun t => (a t)⁻¹ i j) 0) (v : F) :
    ∃ b, HasDerivAt (fun t => (τ).toFun (a t) v) b 0 := by
  have hentry (i : BallLeviVariable r) : DifferentiableAt ℝ (fun t => ballLeviEntries (a t) i) 0 := by
    cases i with
    | inl ij => exact hd ij.1 ij.2
    | inr ij => exact hi ij.1 ij.2
  obtain ⟨n, q, T, hT⟩ := isRegular_ballLeviDualAction e s k
  have hfun (t : ℝ) : (τ).toFun (a t) v = ∑ i, eval (ballLeviEntries (a t)) (q i) • T i v := by
    rw [hT _ (ha t)]
    simp
  simp_rw [hfun]
  have h (i : Fin n) := (Langlands.hasDerivAt_mvPolynomial_aeval
    (fun j => (hentry j).hasDerivAt) (q i)).smul_const (T i v)
  exact ⟨_, by simpa only [aeval_eq_eval] using HasDerivAt.fun_sum (fun i _ => h i)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable (hsk : (r : ℤ) + 1 ≤ k - s)

local notation "W" => ballLeviDualSectionWeight e s k hsk
local notation "hW" => ballLeviDualSectionWeight_apply e s k hsk
local notation "D" => ballPolynomialLieAction W τ (isRegular_ballLeviDualAction e s k) hW (d := d)
local notation "L²" => Lp F 2 (ballMeasure r)

/-- The origin evaluation paired with the dual highest-vector functional on the fiber. -/
def ballHighestFunctional : Module.Dual ℂ (ballPolynomialDomain W) :=
  ((ballLeviDualHighestFunctional e s k).comp (ballEvaluateOrigin W τ hW)).toLinearMap.comp
    (ballPolynomialDomain W).subtype

theorem ballHighestFunctional_ne_zero : ballHighestFunctional e s k hsk ≠ 0 := by
  intro h
  apply ballLeviDualHighestFunctional_ne_zero e s k
  ext v
  have he := DFunLike.congr_fun h (ballPolynomialGenerator W 1 v)
  change ballLeviDualHighestFunctional e s k (ballEvaluateOrigin W τ hW (ballPolynomialToLp W 1 v)) =
    0 at he
  change ballLeviDualHighestFunctional e s k v = 0
  rwa [ballEvaluateOrigin_constants W τ hW v] at he

/-- The right highest-weight equation for the Borel that puts the negative coordinate
first and orders the positive coordinates increasingly. -/
theorem ballHighestFunctional_comp_lie
    (Y : HarrisUnitaryLieAlgebra (r + 1) I)
    (hupper : ((Y.matrices d).submatrix Fin.castSucc Fin.castSucc).BlockTriangular id)
    (hcolumn : ∀ i : Fin r, Y.matrices d i.castSucc last = 0) :
    (ballHighestFunctional e s k hsk).comp (D Y) =
      ((k : ℂ) * Y.matrices d last last +
        ∑ i : Fin r, ((s : ℂ) - (hwWeight (fun _ : Unit => e) () i : ℂ)) *
          Y.matrices d i.castSucc i.castSucc) • ballHighestFunctional e s k hsk := by
  let X := Y.matrices d
  let Z := (-X).submatrix Fin.castSucc Fin.castSucc
  have hZ : Z.BlockTriangular id := by
    intro i j hij
    change -X i.castSucc j.castSucc = 0
    exact neg_eq_zero.mpr (hupper hij)
  let g := upperCurveUnit Z hZ
  let z := expLineUnit (-X last last)
  let a (t : ℝ) := ballLevi ((g t)⁻¹ : Mˣ).val ((z t)⁻¹ : ℂˣ).val
  let b (t : ℝ) := ballLevi (g t).val (z t).val
  have ha (t : ℝ) : a t ∈ ballComplexLeviSet r := ballLevi_mem_complex _ _
  have hib (t : ℝ) : (b t)⁻¹ = a t := ballLevi_inv _ _
  have hia (t : ℝ) : (a t)⁻¹ = b t := (ballLevi_inv _ _).trans (by simp [b])
  have hb0 : b 0 = 1 := by
    simp [b, g, z, upperCurveUnit_val, upperCurveMatrix_zero, expLineUnit]
  have ha0 : a 0 = 1 := by rw [← hib, hb0, inv_one]
  have hbd (i j : Fin (r + 1)) : HasDerivAt (fun t => b t i j)
      (ballLeviTangentAtOrigin (-X) i j) 0 := by
    apply hasDerivAt_block_entries
    · intro p q
      change HasDerivAt (fun t => (g t).val p q) (Z p q) 0
      simpa only [g, upperCurveUnit_val] using hasDerivAt_upperCurveMatrix_entry Z p q
    · exact hasDerivAt_exp_line _
  have had (i j : Fin (r + 1)) : HasDerivAt (fun t => a t i j)
      (ballLeviTangentAtOrigin X i j) 0 := by
    simpa only [hib, ballLeviTangentAtOrigin_neg, Matrix.neg_apply, neg_neg] using
      hasDerivAt_inverse_entries hb0 hbd i j
  have haid (i j : Fin (r + 1)) : HasDerivAt (fun t => (a t)⁻¹ i j)
      (ballLeviTangentAtOrigin (-X) i j) 0 := by
    simpa only [hia] using hbd i j
  let ω : ℂ := (k : ℂ) * X last last + ∑ i : Fin r,
    ((s : ℂ) - (hwWeight (fun _ : Unit => e) () i : ℂ)) * X i.castSucc i.castSucc
  let f := ballLeviDualHighestFunctional e s k
  have hfa (t : ℝ) (v : F) : f ((τ).toFun (a t) v) = Complex.exp ((t : ℂ) * ω) * f v := by
    have hg : (g t).val.BlockTriangular id := by
      rw [upperCurveUnit_val]
      exact upperCurveMatrix_upper hZ t
    have hdiag (i : Fin r) : (g t).val i i = (expLineUnit (Z i i) t : ℂ) := by
      rw [upperCurveUnit_val]
      simp [upperCurveMatrix, expLineUnit]
    change ballLeviDualHighestFunctional e s k ((τ).toFun (a t) v) = _
    rw [highestFunctional_apply_inverse_block e s k (g t) (z t) hg _ hdiag]
    congr 1
    simp only [Units.val_zpow_eq_zpow_val, Units.coe_prod, z, expLineUnit, Units.val_mk0,
      ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [ω, Z, Matrix.submatrix_apply, Matrix.neg_apply, Int.cast_neg, Int.cast_sub,
      Int.cast_natCast]
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  apply ballPolynomialDomain_linear_ext W
  intro p v
  obtain ⟨v', hv'⟩ := exists_hasDerivAt_dualLevi e s k a ha
    (fun i j => (had i j).differentiableAt) (fun i j => (haid i j).differentiableAt) v
  have hd := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv'
  change HasDerivAt (fun t => f ((τ).toFun (a t) v)) (f v') 0 at hd
  have he : f v' = ω * f v := by
    simp_rw [hfa] at hd
    exact hd.unique ((hasDerivAt_exp_line ω).mul_const (f v))
  change f (ballEvaluateOrigin W τ hW (D Y (ballPolynomialGenerator W p v) : L²)) =
    ω * f (ballEvaluateOrigin W τ hW (ballPolynomialToLp W p v))
  rw [ballEvaluateOrigin_ballPolynomialLieAction τ W (isRegular_ballLeviDualAction e s k) hW
    (isIrreducibleOnStabilizer_ballLeviDualAction e s k) Y p v v' ha ha0 had haid hv',
    ballEvaluateOrigin_polynomial W τ hW (isIrreducibleOnStabilizer_ballLeviDualAction e s k)]
  simp only [Matrix.neg_apply, hcolumn, neg_zero, mul_zero, Finset.sum_const_zero, zero_smul,
    zero_add, map_smul, he, smul_eq_mul]
  have hev : ballPolynomialVector p v (ballClosedOrigin r) = eval 0 p • v := by
    change ContinuousMap.evalAlgHom ℂ ℂ (ballClosedOrigin r) (aeval ballCoordinate p) • v = _
    rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
    rfl
  rw [hev, map_smul, smul_eq_mul, mul_left_comm]

end Langlands.Shimura
