import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergTripleTorus

/-! # Linear coordinates for the opposite Heisenberg subgroups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.GroupScheme.SU3Root SU21
open ClassicalForm
open scoped _root_.Matrix ComplexConjugate

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

/-- The short plane and the doubled line in the upper triangular Lie algebra. -/
def upperLog : (ℂ × ℝ) →ₗ[ℝ] Mat 3 where
  toFun x := !![0, -r₂ * conj x.1, -Complex.I * x.2; 0, 0, -r₂ * x.1; 0, 0, 0]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

/-- The opposite coordinates are the negative conjugate transpose. -/
def lowerLog : (ℂ × ℝ) →ₗ[ℝ] Mat 3 where
  toFun x := -(upperLog x)ᴴ
  map_add' x y := by rw [map_add, Matrix.conjTranspose_add, neg_add]
  map_smul' c x := by simp

theorem lowerLog_apply (x : ℂ × ℝ) : lowerLog x = -(upperLog x)ᴴ := rfl

theorem lowerLog_gram (x : ℂ × ℝ) : lowerLog x = gram ℂ * upperLog x * gram ℂ := by
  rw [lowerLog_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, upperLog, Matrix.mul_apply, Fin.sum_univ_three]

section
open scoped _root_.Matrix.Norms.Operator

private theorem exp_cube {A : Mat 3} (hA : A ^ 3 = 0) :
    NormedSpace.exp A = 1 + A + (2 : ℂ)⁻¹ • A ^ 2 := by
  let f := fun k : ℕ => (k.factorial : ℂ)⁻¹ • A ^ k
  have h : HasSum f (∑ k ∈ Finset.range 3, f k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have h : 3 ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    simp [f, pow_add, hA]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).unique h).trans ?_
  norm_num [f, Finset.sum_range_succ, Nat.factorial]

end

theorem exp_upperLog (x : ℂ × ℝ) : NormedSpace.exp (upperLog x) = (upperMatrix x).val.val := by
  have h : upperLog x ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, upperLog]
  rw [exp_cube h, upperMatrix, n_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, upperLog, pivot, real_conjugation, skewCoord, map_ofNat]
  ring

theorem exp_lowerLog (x : ℂ × ℝ) : NormedSpace.exp (lowerLog x) = (lowerMatrix x).val.val := by
  rw [lowerLog_gram]
  let W := (w ℝ ℂ).val
  change NormedSpace.exp (W.val * upperLog x * W⁻¹.val) = W.val * (upperMatrix x).val.val * W.val
  rw [Matrix.exp_units_conj, exp_upperLog]
  rfl

namespace Triple

variable {n : ℕ} (T : Triple n)

/-- The upper Lie coordinates in the ambient group. -/
def upper : (ℂ × ℝ) →ₗ[ℝ] Mat n := (T.corner.push.restrictScalars ℝ).comp upperLog

/-- The lower Lie coordinates in the ambient group. -/
def lower : (ℂ × ℝ) →ₗ[ℝ] Mat n := (T.corner.push.restrictScalars ℝ).comp lowerLog

theorem lower_apply (x : ℂ × ℝ) : T.lower x = -(T.upper x)ᴴ := by
  change T.corner.push (lowerLog x) = -(T.corner.push (upperLog x))ᴴ
  rw [lowerLog_apply, map_neg, Corner.push_star]

theorem exp_upper (x : ℂ × ℝ) : NormedSpace.exp (T.upper x) = (T.hom (upperMatrix x)).val.val := by
  rw [hom_val, ← exp_upperLog, Corner.extend_exp]
  rfl

theorem exp_lower (x : ℂ × ℝ) : NormedSpace.exp (T.lower x) = (T.hom (lowerMatrix x)).val.val := by
  rw [hom_val, ← exp_lowerLog, Corner.extend_exp]
  rfl

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "U" n:max => QuasiSplitUnitary.groupOf Complex.conjAe n

variable {S P Q : ParabolicPair (unitaryReal n)} {B : RootBases S} {a : WeylLift S P}
  {b : WeylLift S Q} {F : ClassicalTits.Frame .linear n ℂ (U n)} {J : P.splitPart}

private theorem frame_exp {v : WeylLift P Q} (c : Frame v) (B : RootBases S) (b : WeylLift S Q)
    (x : ℂ × ℝ) : ((c.rep B b x : U n)).val.val = NormedSpace.exp (c.linear B b x : Mat n) := by
  change ((unitaryReal n).toUnits (((v.reverseExpHomeomorph (c.linear B b x)).val : U n))).val = _
  rw [v.toUnits_reverseExpHomeomorph, coe_expUnit]

/-- Assemble a chart once the two inversion bases have the prescribed linear coordinates. -/
noncomputable def chart (hf : ∀ g, F.read g = g.val.val)
    (hJ : (J : Mat n) = ArchimedeanClassical.splitMatrix .linear ℂ
      (ClassicalTits.axis T.i - ClassicalTits.axis T.i.rev))
    (c : Frame (a.ratio b)) (d : Frame (a.ratio b).inverseLift)
    (hc : ∀ x, (c.linear B b x : Mat n) = T.lower x)
    (hd : ∀ x, (d.linear B a x : Mat n) = T.upper x) : CoordinateChart F B a b J T.i T.j where
  hom := T.hom
  compact := T.compact
  lower := c
  upper := d
  lower_eq x := by
    apply Subtype.ext
    apply Units.ext
    rw [frame_exp, hc, exp_lower]
  upper_eq x := by
    apply Subtype.ext
    apply Units.ext
    rw [frame_exp, hd, exp_upper]
  split := T.split_part hJ
  diagonal z hz := (hf _).trans (T.hom_compact z hz)

end Triple
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
