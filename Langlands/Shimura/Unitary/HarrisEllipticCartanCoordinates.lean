import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Angular coordinates on the Harris elliptic Cartan -/

noncomputable section

open Function NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "E" => (I → Fin n → ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "expG" => harrisUnitaryExp n I d

/-- The imaginary diagonal Lie generators for the elliptic Cartan. -/
def harrisEllipticCartanLie (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    (I → Fin n → ℝ) →ₗ[ℝ] HarrisUnitaryLieModel n I d where
  toFun θ := ⟨fun j => Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I), by
    rw [mem_harrisUnitaryLieModel_iff]
    funext j
    change signatureAdjoint n (if j = d then n - 1 else n)
      (Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I)) =
      -Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I)
    rw [signatureAdjoint_diagonal, Matrix.diagonal_neg]
    congr 1
    funext i
    simp⟩
  map_add' θ φ := by
    apply Subtype.ext
    change (fun j => Matrix.diagonal (fun i => ((θ + φ) j i : ℂ) * Complex.I)) =
      (fun j => Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I)) +
        (fun j => Matrix.diagonal (fun i => (φ j i : ℂ) * Complex.I))
    funext j
    change Matrix.diagonal (fun i => ((θ + φ) j i : ℂ) * Complex.I) =
      Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I) +
        Matrix.diagonal (fun i => (φ j i : ℂ) * Complex.I)
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    simp [Pi.add_apply, Complex.ofReal_add, add_mul]
  map_smul' a θ := by
    apply Subtype.ext
    funext j
    change Matrix.diagonal (fun i => ((a * θ j i : ℝ) : ℂ) * Complex.I) =
      a • Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I)
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [Pi.smul_apply, Complex.real_smul, mul_assoc]

local notation "U" => harrisEllipticCartanLie n I d

theorem harrisEllipticCartanLie_matrix (θ : E) (j : I) :
    (U θ : M) j = Matrix.diagonal (fun i => (θ j i : ℂ) * Complex.I) := rfl

theorem harrisEllipticCartanLie_injective : Function.Injective U := by
  intro θ φ h
  funext j i
  have hi := congrArg (fun X : S => ((X : M) j i i).im) h
  simpa only [harrisEllipticCartanLie_matrix, Matrix.diagonal_apply_eq, Complex.mul_I_im,
    Complex.ofReal_re] using hi

theorem harrisEllipticCartanLie_commute (θ φ : E) : Commute (U θ : M) (U φ : M) := by
  funext j
  change (U θ : M) j * (U φ : M) j = (U φ : M) j * (U θ : M) j
  rw [harrisEllipticCartanLie_matrix, harrisEllipticCartanLie_matrix,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- Exponentiation adds commuting real unitary Lie generators. -/
theorem harrisUnitaryExp_add_of_commute (X Y : S) (h : Commute (X : M) (Y : M)) :
    expG (X + Y) = expG X * expG Y := by
  apply Subtype.ext
  apply Units.ext
  change exp ((X : M) + (Y : M)) = exp (X : M) * exp (Y : M)
  exact exp_add_of_commute h

theorem continuous_harrisUnitaryExp : Continuous (expG : S → G) :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup n I d)).continuous_expG

/-- The elliptic Cartan point with the indicated angles at every real place. -/
def harrisEllipticCartan (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)
    (θ : I → Fin n → ℝ) : HarrisUnitaryGroup n I d :=
  harrisUnitaryExp n I d (harrisEllipticCartanLie n I d θ)

local notation "τ" => harrisEllipticCartan n I d

theorem harrisEllipticCartan_add (θ φ : E) : τ (θ + φ) = τ θ * τ φ := by
  unfold harrisEllipticCartan
  rw [map_add, harrisUnitaryExp_add_of_commute _ _ (harrisEllipticCartanLie_commute θ φ)]

theorem continuous_harrisEllipticCartan : Continuous (τ : E → G) :=
  continuous_harrisUnitaryExp.comp (U).continuous_of_finiteDimensional

theorem harrisEllipticCartan_matrix (θ : E) (j : I) :
    v (τ θ) j = Matrix.diagonal (fun i => Complex.exp ((θ j i : ℂ) * Complex.I)) := by
  rw [harrisEllipticCartan, harrisUnitaryMatrix_exp]
  refine (@Pi.coe_exp I (fun _ : I => Matrix (Fin n) (Fin n) ℂ) _ _ _
    (fun _ => FiniteDimensional.complete ℂ _) (U θ : M) j).trans ?_
  rw [harrisEllipticCartanLie_matrix]
  let a (i : Fin n) : ℂ := (θ j i : ℂ) * Complex.I
  have hdiag : exp (Matrix.diagonal a) = Matrix.diagonal (exp a) := Matrix.exp_diagonal a
  refine hdiag.trans (congrArg Matrix.diagonal (funext fun i => ?_))
  simp only [Pi.exp_def, a, Complex.exp_eq_exp_ℂ]

theorem harrisEllipticCartan_commute_lie (θ φ : E) : Commute (v (τ θ)) (U φ : M) := by
  change Commute (exp (U θ : M)) (U φ : M)
  exact (harrisEllipticCartanLie_commute θ φ).exp_left

/-- Every family of diagonal unit phases is reached with angles of absolute
value at most `π`. -/
def HarrisEllipticCartanCoordinatesStatement : Prop :=
  ∀ (z : I → Fin n → ℂ), (∀ j i, ‖z j i‖ = 1) →
    ∃ θ : E, (∀ j i, |θ j i| ≤ Real.pi) ∧ ∀ j, v (τ θ) j = Matrix.diagonal (z j)

theorem harrisEllipticCartanCoordinates :
    HarrisEllipticCartanCoordinatesStatement (n := n) (I := I) (d := d) := by
  intro z hz
  refine ⟨fun j i => Complex.arg (z j i), fun _ _ => Complex.abs_arg_le_pi _, fun j => ?_⟩
  rw [harrisEllipticCartan_matrix]
  congr 1
  funext i
  have h := Complex.norm_mul_exp_arg_mul_I (z j i)
  simpa only [hz j i, Complex.ofReal_one, one_mul] using h

end Langlands.Shimura
