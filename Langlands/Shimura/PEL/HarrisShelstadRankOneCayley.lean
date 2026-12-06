import Langlands.Shimura.PEL.HarrisShelstadRankOneExponential
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Cayley coordinates on the traceless rank-one Lie algebra. -/

noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" r:max => signatureUnitary 2 r
local notation:max "q" r:max p:max => rankOneQuadraticForm (rankOneSignatureSign r) p
local notation:max "Y" r:max p:max => rankOneLieMatrix r (0, p)

/-- The traceless rank-one skew matrix is `i` times the signature matrix. -/
theorem rankOneLieMatrix_scalar_zero (r : ℕ) (p : V) :
    Y r p = Complex.I • rankOneSignatureMatrix r p := by
  simp [rankOneLieMatrix]

private theorem rankOneSignatureMatrix_mul_self (r : ℕ) (p : V) :
    rankOneSignatureMatrix r p * rankOneSignatureMatrix r p = q r p • (1 : Mat) := by
  rcases p with ⟨x, z⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneSignatureMatrix, rankOneQuadraticForm, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, ← Complex.mul_conj, pow_two] <;> ring

private theorem rankOneLieMatrix_mul_self (r : ℕ) (p : V) :
    Y r p * Y r p = -(q r p) • (1 : Mat) := by
  rw [rankOneLieMatrix_scalar_zero, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    rankOneSignatureMatrix_mul_self, neg_one_smul, neg_smul]

/-- The Cayley map for a traceless skew matrix with square `-s`, written as a linear
combination of that matrix and the identity. -/
def rankOneCayleyMatrix (r : ℕ) (p : V) : Mat :=
  let s := q r p
  ((1 - s) / (1 + s)) • (1 : Mat) + (2 / (1 + s)) • Y r p

@[simp] theorem rankOneCayleyMatrix_zero (r : ℕ) : rankOneCayleyMatrix r 0 = 1 := by
  simp [rankOneCayleyMatrix, rankOneQuadraticForm, rankOneLieMatrix_scalar_zero]

private theorem rankOneCayley_scale_ne_zero (r : ℕ) (p : V) (hs : q r p ≠ -1) :
    2 / (1 + q r p) ≠ 0 := by
  apply div_ne_zero (by norm_num)
  exact fun h => hs (by linarith)

theorem rankOneCayleyMatrix_mul_one_sub (r : ℕ) (p : V) (hs : q r p ≠ -1) :
    rankOneCayleyMatrix r p * (1 - Y r p) = 1 + Y r p := by
  let s := q r p
  let a := (1 - s) / (1 + s)
  let b := 2 / (1 + s)
  have hs' : 1 + s ≠ 0 := fun h => hs (by linarith)
  have h₁ : a + b * s = 1 := by dsimp [a, b]; field_simp; ring
  have h₂ : b - a = 1 := by dsimp [a, b]; field_simp; ring
  change (a • (1 : Mat) + b • Y r p) * (1 - Y r p) = _
  calc
    _ = (a + b * s) • (1 : Mat) + (b - a) • Y r p := by
      rw [mul_sub, mul_one, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        rankOneLieMatrix_mul_self, smul_smul]
      module
    _ = _ := by rw [h₁, h₂, one_smul, one_smul]

private theorem signatureAdjoint_rankOneCayleyMatrix (r : ℕ) (p : V) :
    signatureAdjoint 2 r (rankOneCayleyMatrix r p) =
      ((1 - q r p) / (1 + q r p)) • (1 : Mat) - (2 / (1 + q r p)) • Y r p := by
  simp [rankOneCayleyMatrix, AlgebraInvolution.apply_one, sub_eq_add_neg]

private theorem cayley_mul_dual (r : ℕ) (p : V) (a b : ℝ) :
    (a • (1 : Mat) + b • Y r p) * (a • (1 : Mat) - b • Y r p) =
      (a ^ 2 + b ^ 2 * q r p) • (1 : Mat) := by
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    rankOneLieMatrix_mul_self, smul_smul]
  module

private theorem cayley_scalar (s : ℝ) (hs : s ≠ -1) :
    ((1 - s) / (1 + s)) ^ 2 + (2 / (1 + s)) ^ 2 * s = 1 := by
  have h : 1 + s ≠ 0 := fun h => hs (by linarith)
  field_simp
  ring

/-- The Cayley image in the signature-unitary group, on the discriminant domain `s ≠ -1`. -/
def rankOneCayleyUnitary (r : ℕ) (p : V) (hs : q r p ≠ -1) : U r := by
  let A := rankOneCayleyMatrix r p
  let B := signatureAdjoint 2 r A
  have hAB : A * B = 1 := by
    change rankOneCayleyMatrix r p * signatureAdjoint 2 r (rankOneCayleyMatrix r p) = 1
    rw [signatureAdjoint_rankOneCayleyMatrix, rankOneCayleyMatrix, cayley_mul_dual,
      cayley_scalar _ hs, one_smul]
  have hBA : B * A = 1 := by
    change signatureAdjoint 2 r (rankOneCayleyMatrix r p) * rankOneCayleyMatrix r p = 1
    rw [signatureAdjoint_rankOneCayleyMatrix, rankOneCayleyMatrix]
    have h := cayley_mul_dual r p ((1 - q r p) / (1 + q r p)) (-(2 / (1 + q r p)))
    rw [neg_sq, cayley_scalar _ hs, one_smul] at h
    simpa only [sub_eq_add_neg, neg_smul, neg_neg] using h
  let g : Matˣ := ⟨A, B, hAB, hBA⟩
  exact ⟨g, ((signatureAdjoint 2 r).mem_unitary_iff g).mpr hAB⟩

@[simp] theorem rankOneCayleyUnitary_val (r : ℕ) (p : V) (hs : q r p ≠ -1) :
    (rankOneCayleyUnitary r p hs).val.val = rankOneCayleyMatrix r p := rfl

theorem rankOneCayleyMatrix_adjoint (r : ℕ) (p : V) (g : U r) :
    rankOneCayleyMatrix r (rankOneAdjointEquiv g p) =
      g.val.val * rankOneCayleyMatrix r p * (g.val⁻¹).val := by
  simp only [rankOneCayleyMatrix, rankOneQuadraticForm_adjointEquiv, rankOneLieMatrix_scalar_zero,
    rankOneSignatureMatrix_adjointEquiv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, Units.mul_inv]

theorem rankOneCayleyMatrix_eq_iff (r : ℕ) {p p' : V} (he : q r p = q r p') (hs : q r p ≠ -1) :
    rankOneCayleyMatrix r p = rankOneCayleyMatrix r p' ↔ p = p' := by
  constructor
  · intro h
    have hb := rankOneCayley_scale_ne_zero r p hs
    simp only [rankOneCayleyMatrix, ← he, add_right_inj, rankOneLieMatrix_scalar_zero] at h
    exact (rankOneSignatureMatrix_injective r)
      ((smul_right_injective Mat Complex.I_ne_zero) ((smul_right_injective Mat hb) h))
  · rintro rfl
    rfl

/-- The Cayley image has the same unitary stabilizer as the traceless skew matrix. -/
def HarrisShelstadRankOneCayleyStatement : Prop :=
  ∀ (r : ℕ) (p : V), q r p ≠ -1 → ∀ g : U r,
    g ∈ rankOneCentralizer r p ↔ Commute g.val.val (rankOneCayleyMatrix r p)

theorem harrisShelstadRankOneCayley : HarrisShelstadRankOneCayleyStatement := by
  intro r p hs g
  rw [mem_rankOneCentralizer_iff, ← rankOneCayleyMatrix_eq_iff r (rankOneQuadraticForm_adjointEquiv g p)
    (fun h => hs ((rankOneQuadraticForm_adjointEquiv g p).symm.trans h)), rankOneCayleyMatrix_adjoint]
  constructor
  · intro h
    change g.val.val * rankOneCayleyMatrix r p = rankOneCayleyMatrix r p * g.val.val
    simpa only [mul_assoc, Units.inv_mul, mul_one] using congrArg (fun A : Mat => A * g.val.val) h
  · intro h
    rw [h.eq, mul_assoc, Units.mul_inv, mul_one]

end Langlands.Shimura.KottwitzReal
