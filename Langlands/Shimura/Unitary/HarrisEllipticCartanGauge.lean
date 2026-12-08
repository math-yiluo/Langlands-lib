import Langlands.Shimura.Unitary.HarrisEllipticCartanCoordinates
import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Row phases as coordinates for the left elliptic Cartan action -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "E" => (I → Fin n → ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "τ" => harrisEllipticCartan n I d
local notation "A" => Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- Rotate a nonzero complex entry to a prescribed angle in the right half-plane. -/
theorem phaseRotation_rightHalfPlane {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : s + z.arg ∈ A) :
    0 < (Complex.exp ((s : ℂ) * Complex.I) * z).re ∧
      (Complex.exp ((s : ℂ) * Complex.I) * z).arg = s + z.arg := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : Complex.exp ((s : ℂ) * Complex.I) * z =
      (‖z‖ : ℂ) * Complex.exp (((s + z.arg : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp ((s : ℂ) * Complex.I) * ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by
        rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_add, add_mul]
  rw [h]
  constructor
  · rw [Complex.exp_mul_I, Complex.mul_re]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, add_zero]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo hs)
  · rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩

/-- The angular box in which the chosen matrix entries lie in the right half-plane. -/
def harrisCartanAngleBox (n : ℕ) (I : Type) : Set (I → Fin n → ℝ) :=
  {θ | ∀ j i, θ j i ∈ A}

/-- The open set where all chosen pivot entries have positive real part. -/
def harrisEllipticPivotDomain (k : I → Fin n → Fin n) : Set G :=
  {g | ∀ j i, 0 < (v g j i (k j i)).re}

/-- The phases of the selected entries, one in each row at each place. -/
def harrisEllipticPivotAngles (k : I → Fin n → Fin n) (g : G) : E :=
  fun j i => (v g j i (k j i)).arg

private theorem continuous_pivot_entry (k : I → Fin n → Fin n) (j : I) (i : Fin n) :
    Continuous (fun g : G => v g j i (k j i)) := by
  let f : M →ₗ[ℝ] ℂ :=
    { toFun := fun X => X j i (k j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact f.continuous_of_finiteDimensional.comp (Units.continuous_val.comp continuous_subtype_val)

theorem isOpen_harrisEllipticPivotDomain (k : I → Fin n → Fin n) :
    IsOpen (harrisEllipticPivotDomain (d := d) k) := by
  have h : harrisEllipticPivotDomain (d := d) k =
      ⋂ j, ⋂ i, {g : G | 0 < (v g j i (k j i)).re} := by
    ext g
    simp [harrisEllipticPivotDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pivot_entry k j i))

theorem continuousOn_harrisEllipticPivotAngles (k : I → Fin n → Fin n) :
    ContinuousOn (harrisEllipticPivotAngles (d := d) k) (harrisEllipticPivotDomain k) := by
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun i => ?_
  intro g hg
  exact (ContinuousAt.comp (f := fun y : G => v y j i (k j i))
    (Complex.continuousAt_arg (Or.inl (hg j i)))
    (continuous_pivot_entry k j i).continuousAt).continuousWithinAt

private theorem ellipticCartan_row_mul (θ : E) (g : G) (j : I) (i l : Fin n) :
    v (τ θ * g) j i l = Complex.exp ((θ j i : ℂ) * Complex.I) * v g j i l := by
  change ((v (τ θ) j) * v g j) i l = _
  rw [harrisEllipticCartan_matrix, Matrix.diagonal_mul]

theorem eventually_harrisEllipticPivotAngles_add (k : I → Fin n → Fin n) (g : G)
    (hg : g ∈ harrisEllipticPivotDomain k) :
    ∀ᶠ θ in 𝓝 (0 : E), harrisEllipticPivotAngles k (τ θ * g) =
      harrisEllipticPivotAngles k g + θ := by
  let z (j : I) (i : Fin n) := v g j i (k j i)
  have ha (j : I) (i : Fin n) : (z j i).arg ∈ A :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg j i)))
  let Q : Set E := ⋂ j, ⋂ i, {θ | θ j i + (z j i).arg ∈ A}
  have hQ : IsOpen Q := isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => by
    have h₁ : Continuous (fun θ : E => θ j) := continuous_apply j
    have h₂ : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
    exact isOpen_Ioo.preimage ((h₂.comp h₁).add continuous_const)
  have h0 : (0 : E) ∈ Q := by
    simp only [Q, mem_iInter, mem_ofPred_eq, Pi.zero_apply, zero_add]
    exact ha
  filter_upwards [hQ.mem_nhds h0] with θ hθ
  funext j i
  have hj : θ j i + (z j i).arg ∈ A := mem_iInter.mp (mem_iInter.mp hθ j) i
  change (v (τ θ * g) j i (k j i)).arg = (z j i).arg + θ j i
  rw [ellipticCartan_row_mul, add_comm]
  exact (phaseRotation_rightHalfPlane (ne_of_apply_ne Complex.re (by
    simpa only [Complex.zero_re] using (hg j i).ne')) hj).2

theorem differentiableAt_harrisEllipticPivotAngles_cayley {r : ℕ} (k : I → Fin (r + 1) → Fin (r + 1))
    (g : HarrisUnitaryGroup (r + 1) I d) (hg : g ∈ harrisEllipticPivotDomain k) :
    DifferentiableAt ℝ (fun x => harrisEllipticPivotAngles k (g * harrisCayleyPoint (r + 1) I d x)) 0 := by
  let v' := harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
  let M' := I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
  let p' := harrisCayleyPoint (r + 1) I d
  refine differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun i => ?_
  let f : M' →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap
    { toFun := fun X : M' => X j i (k j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
  have hC : DifferentiableAt ℝ (fun x => v' (p' x)) 0 := by
    have h0 := zero_mem_harrisCayleyDomain (n := r + 1) (I := I) (d := d)
    refine (analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint _ h0).differentiableAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_harrisCayleyDomain.mem_nhds h0] with x hx
    exact harrisUnitaryMatrix_harrisCayleyPoint hx
  have hd := hC.const_mul (v' g)
  have hf := f.differentiableAt.comp _ hd
  have h0 : f (v' g * v' (p' 0)) = v' g j i (k j i) := by
    rw [show p' 0 = 1 from harrisCayleyPoint_zero]
    change f (v' g * (1 : M')) = _
    rw [mul_one]
    rfl
  have hlog := (Complex.hasStrictFDerivAt_log_real (Or.inl (hg j i))).differentiableAt
  have hlog' := Complex.imCLM.differentiableAt.comp _ hlog
  have hθ : DifferentiableAt ℝ Complex.arg (f (v' g * v' (p' 0))) := by
    rw [h0]
    exact (show DifferentiableAt ℝ (fun z : ℂ => z.log.im) (v' g j i (k j i)) from hlog').congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Complex.log_im z).symm)
  exact DifferentiableAt.comp (f := fun x => f (v' g * v' (p' x))) 0 hθ hf

omit [Fintype I] in
private theorem exists_row_pivot (g : G) (j : I) (i : Fin n) :
    ∃ k : Fin n, v g j i k ≠ 0 := by
  by_contra! h
  have hu : v g * v g⁻¹ = 1 := by
    change (↑(g.val * g.val⁻¹) : M) = 1
    rw [mul_inv_cancel]
    rfl
  have he := congrArg (fun X : M => X j i i) hu
  simp [Pi.mul_apply, Matrix.mul_apply, h] at he

/-- Row-phase coordinates for the elliptic Cartan can be assigned arbitrarily
in the angular box by left multiplication, after selecting a pivot in every row. -/
def HarrisEllipticPivotCoverageStatement : Prop :=
  ∀ (g : G) (a : E), a ∈ harrisCartanAngleBox n I →
    ∃ (k : I → Fin n → Fin n) (θ : E), τ θ * g ∈ harrisEllipticPivotDomain k ∧
      harrisEllipticPivotAngles k (τ θ * g) = a

theorem harrisEllipticPivotCoverage :
    HarrisEllipticPivotCoverageStatement (n := n) (I := I) (d := d) := by
  intro g a ha
  choose k hk using exists_row_pivot g
  let θ (j : I) (i : Fin n) := a j i - (v g j i (k j i)).arg
  have h (j : I) (i : Fin n) :
      0 < (v (τ θ * g) j i (k j i)).re ∧ (v (τ θ * g) j i (k j i)).arg = a j i := by
    rw [ellipticCartan_row_mul]
    have hsum : θ j i + (v g j i (k j i)).arg = a j i := sub_add_cancel _ _
    have h' := phaseRotation_rightHalfPlane (hk j i) (show θ j i + (v g j i (k j i)).arg ∈ A by
      rw [hsum]; exact ha j i)
    rwa [hsum] at h'
  exact ⟨k, θ, fun j i => (h j i).1, funext fun j => funext fun i => (h j i).2⟩

end Langlands.Shimura
