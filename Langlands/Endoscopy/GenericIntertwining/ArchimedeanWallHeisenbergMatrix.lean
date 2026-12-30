import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Langlands.Endoscopy.SU21.Coordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexTests

/-! # Matrix coordinates for a multipliable real wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.GroupScheme.SU3Root SU21
open scoped ComplexConjugate

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℂ

theorem real_conjugation (z : ℂ) : conjugation ℝ ℂ z = conj z := by
  have h : Complex.conjAe ≠ 1 := by
    intro e
    have t := DFunLike.congr_fun e Complex.I
    change conj Complex.I = Complex.I at t
    have t' := congrArg Complex.im t
    norm_num at t'
  rw [← conjugation_unique ℝ ℂ Complex.conjAe h]
  rfl

/-- The stabilizer of the first basis vector is the upper Heisenberg subgroup. -/
theorem upper_of_column (g : U₃) (h₀ : (g.val : Mat₃) 0 0 = 1)
    (h₁ : (g.val : Mat₃) 1 0 = 0) (h₂ : (g.val : Mat₃) 2 0 = 0) :
    ∃ (b : ℂ) (c : TraceZero ℝ ℂ), n b c = g := by
  apply (upper_iff g).mp
  have hr (j : Fin 3) : (g.val : Mat₃) 2 j = gram ℂ 0 j := by
    have e := congrArg (fun X : Mat₃ => X 0 j) g.property.2
    simpa [conjugateTranspose, gram, Matrix.mul_apply, Fin.sum_univ_three, h₀, h₁, h₂] using e
  have h₂₁ : (g.val : Mat₃) 2 1 = 0 := hr 1
  have h₂₂ : (g.val : Mat₃) 2 2 = 1 := hr 2
  have hd : (g.val : Mat₃).det = 1 := congrArg Units.val g.property.1
  simp [Matrix.det_fin_three, h₀, h₁, h₂, h₂₁, h₂₂] at hd
  constructor
  · intro i
    fin_cases i
    exacts [h₀, hd, h₂₂]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₂₁ | contradiction

/-- Equal first columns give the same right coset of the upper subgroup. -/
theorem factor_of_column (g k : U₃) (h : ∀ i, (g.val : Mat₃) i 0 = (k.val : Mat₃) i 0) :
    ∃ (b : ℂ) (c : TraceZero ℝ ℂ), g = k * n b c := by
  have e (i : Fin 3) : ((k⁻¹ * g).val : Mat₃) i 0 = (1 : Mat₃) i 0 := by
    calc
      _ = ((k⁻¹ * k).val : Mat₃) i 0 := by
        change (((k⁻¹).val : Mat₃) * (g.val : Mat₃)) i 0 = (((k⁻¹).val : Mat₃) * (k.val : Mat₃)) i 0
        simp only [Matrix.mul_apply, h]
      _ = _ := by rw [inv_mul_cancel]; rfl
  obtain ⟨b,c,hbc⟩ := upper_of_column (k⁻¹ * g) (by simpa using e 0)
    (by simpa using e 1) (by simpa using e 2)
  exact ⟨b,c,by rw [hbc, mul_inv_cancel_left]⟩

open ComplexKernel (SU)
open scoped Matrix ComplexKernel

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

private theorem sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

/-- Fix the positive line and use the given matrix on its negative complement in
basis `(e₀ − e₂)/√2, e₁`. -/
def negativeBlock (A : Mat₂) : Mat₃ :=
  !![(1 + A 0 0) / 2, r₂ * A 0 1, (1 - A 0 0) / 2;
     r₂ * A 1 0, A 1 1, -r₂ * A 1 0;
     (1 - A 0 0) / 2, -r₂ * A 0 1, (1 + A 0 0) / 2]

private theorem block_one : negativeBlock 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [negativeBlock, Matrix.one_apply]

set_option maxHeartbeats 800000 in
private theorem block_mul (A B : Mat₂) : negativeBlock (A * B) = negativeBlock A * negativeBlock B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negativeBlock, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [sqrt_sq] <;> ring

private theorem block_det (A : Mat₂) : (negativeBlock A).det = A.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, negativeBlock]
  ring_nf
  rw [sqrt_sq]
  ring

private theorem block_star (A : Mat₂) :
    conjugateTranspose (fieldInvolution ℝ ℂ) (negativeBlock A) = negativeBlock (star A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugateTranspose, negativeBlock, map_ofNat, real_conjugation]

private theorem block_commute (A : Mat₂) : gram ℂ * negativeBlock A = negativeBlock A * gram ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negativeBlock, gram, Matrix.mul_apply, Fin.sum_univ_three]

private theorem block_form (k : SU) : PreservesForm (fieldInvolution ℝ ℂ) (negativeBlock k.val) := by
  have hk : star k.val * k.val = 1 := k.property.1.1
  rw [PreservesForm, block_star, Matrix.mul_assoc, block_commute, ← Matrix.mul_assoc,
    ← block_mul, hk, block_one, Matrix.one_mul]

private def compactHom : SU →* U₃ where
  toFun k := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (negativeBlock k.val)
    (by rw [block_det, show k.val.det = 1 from k.property.2]; exact one_ne_zero),
    Units.ext (show (negativeBlock k.val).det = 1 from (block_det k.val).trans k.property.2),
    block_form k⟩
  map_one' := Subtype.ext (Units.ext block_one)
  map_mul' k l := Subtype.ext (Units.ext (block_mul k.val l.val))

/-- Inclusion of the compact rank-one factor into the real special unitary group. -/
def compactBlock : SU →ₜ* U₃ where
  toMonoidHom := compactHom
  continuous_toFun := by
    have h : Continuous fun k : SU => ((compactHom k).val : Mat₃) := by
      change Continuous fun k : SU => negativeBlock k.val
      have he (a b : Fin 2) : Continuous fun k : SU => k.val a b :=
        continuous_subtype_val.matrix_elem a b
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j
      · exact (continuous_const.add (he 0 0)).div_const _
      · exact continuous_const.mul (he 0 1)
      · exact (continuous_const.sub (he 0 0)).div_const _
      · exact continuous_const.mul (he 1 0)
      · exact he 1 1
      · exact continuous_const.mul (he 1 0)
      · exact (continuous_const.sub (he 0 0)).div_const _
      · exact continuous_const.mul (he 0 1)
      · exact (continuous_const.add (he 0 0)).div_const _
    apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    refine ⟨h, ?_⟩
    have he := h.comp (continuous_inv (G := SU))
    simp only [Function.comp_def, map_inv] at he
    exact he

theorem compactBlock_val (k : SU) : ((compactBlock k).val : Mat₃) = negativeBlock k.val := rfl

theorem compactBlock_commute (k : SU) : w ℝ ℂ * compactBlock k = compactBlock k * w ℝ ℂ :=
  Subtype.ext (Units.ext (block_commute k.val))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
