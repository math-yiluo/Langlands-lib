import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # The signature `(1,1)` exchange in the Harris real group -/

noncomputable section

open Algebra NumberField Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

section MatrixPoints

variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

/-- Matrix tuples satisfying the Harris similitude identity lift to actual
real points with the specified common multiplier. -/
theorem exists_point_of_mul_involution_eq_scalar (N : M) (c : ℝˣ)
    (hN : N * s N = algebraMap ℝ M (c : ℝ)) :
    ∃ x : G, multiplier σ x = c ∧ pointMatrices D C x = N := by
  let e := D.realMatrixEquiv C
  let N' : M := s N * algebraMap ℝ M ((c⁻¹ : ℝˣ) : ℝ)
  have hNN' : N * N' = 1 := by
    change N * (s N * algebraMap ℝ M ((c⁻¹ : ℝˣ) : ℝ)) = 1
    rw [← mul_assoc, hN, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hN'N : N' * N = 1 := funext fun τ => mul_eq_one_comm.mp (congrFun hNN' τ)
  let a : Bˣ := Units.map e.symm.toMonoidHom (⟨N, N', hNN', hN'N⟩ : Mˣ)
  have ha : e (a : B) = N := e.apply_symm_apply _
  let x : G := ⟨(a, c), by
    apply ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff (a, c)).mpr
    apply e.injective
    rw [map_mul, D.realMatrixEquiv_involution C, AlgEquiv.commutes]
    change e (a : B) * s (e (a : B)) = _
    rwa [ha]⟩
  exact ⟨x, rfl, ha⟩

/-- A negative multiplier forces signature `(1,1)` at the only real
place. -/
theorem rankTwo_singlePlace_of_multiplier_neg (x : G) (hx : (multiplier σ x : ℝ) < 0) :
    n = 2 ∧ ∀ τ : E →+* ℝ, τ = C.distinguished := by
  have h : ¬ (3 ≤ n ∨ ∃ τ : E →+* ℝ, τ ≠ C.distinguished) := fun hr =>
    (not_lt_of_ge (D.realMultiplier_positive C hr x).le) hx
  have hn := C.rank_gt_one
  refine ⟨by omega, fun τ => ?_⟩
  by_contra ht
  exact h (Or.inr ⟨τ, ht⟩)

end MatrixPoints

section RankTwo

variable (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "M₀" => Matrix (Fin 2) (Fin 2) ℂ

private def exchangeMatrix : M₀ := !![0, 1; 1, 0]

private theorem exchangeMatrix_similitude :
    exchangeMatrix * signatureAdjoint 2 1 exchangeMatrix = algebraMap ℝ M₀ (-1) := by
  change exchangeMatrix * (signatureMatrix 2 1 * exchangeMatrixᴴ * signatureMatrix 2 1) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exchangeMatrix, signatureMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply]

/-- The coordinate exchange lifts to a real point of multiplier `-1`
when the Harris signature is `(1,1)` at the only real place. -/
def HarrisRankTwoExchangeStatement : Prop :=
  (∀ τ : E →+* ℝ, τ = C.distinguished) →
    ∃ x : G, multiplier σ x = -1 ∧
      ∀ τ : E →+* ℝ, pointMatrices D C x τ = !![0, 1; 1, 0]

theorem harrisRankTwoExchange : HarrisRankTwoExchangeStatement D C := by
  intro hplace
  let N : (E →+* ℝ) → M₀ := fun _ => exchangeMatrix
  have hN : N * harrisArchimedeanInvolution 2 (E →+* ℝ) C.distinguished N =
      algebraMap ℝ ((E →+* ℝ) → M₀) (-1) := by
    funext τ
    have hτ : (if τ = C.distinguished then 2 - 1 else 2) = 1 := by simp [hplace τ]
    change N τ * signatureAdjoint 2 (if τ = C.distinguished then 2 - 1 else 2) (N τ) = _
    rw [hτ]
    exact exchangeMatrix_similitude
  obtain ⟨x, hx, hmat⟩ := exists_point_of_mul_involution_eq_scalar D C N (-1) hN
  exact ⟨x, hx, fun τ => congrFun hmat τ⟩

/-- Exchanging the two diagonal eigenvalues in signature `(1,1)` preserves
ordinary conjugacy in the full Harris real point group. -/
theorem isConj_of_rankTwoDiagonalExchange (hplace : ∀ τ : E →+* ℝ, τ = C.distinguished)
    {γ δ : G} {d : (E →+* ℝ) → Fin 2 → ℂ}
    (hγ : ∀ τ, pointMatrices D C γ τ = diagonal (d τ))
    (hδ : ∀ τ, pointMatrices D C δ τ = diagonal (d τ ∘ Equiv.swap 0 1)) :
    IsConj γ δ := by
  obtain ⟨x, -, hx⟩ := harrisRankTwoExchange D C hplace
  refine isConj_iff.mpr ⟨x, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply pointMatrices_injective D C
  simp only [pointMatrices_mul]
  funext τ
  change pointMatrices D C x τ * pointMatrices D C γ τ =
    pointMatrices D C δ τ * pointMatrices D C x τ
  rw [hγ τ, hδ τ, hx τ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]

end RankTwo

end Langlands.Shimura.KottwitzReal
