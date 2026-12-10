import Langlands.Shimura.PEL.HarrisActualCoefficientDifferential
import Langlands.Shimura.PEL.HarrisSplitCoefficientWeylTrace

/-! # The extremal weights of a Harris coefficient -/

noncomputable section

open Langlands.GroupScheme
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "V" => (ℂ ⊗[L] W)
local notation "σ" => D.rationalInvolution
local notation "j₋" => (⟨n - 1, by omega⟩ : Fin n)

/-- The diagonal basis has least exponent given by the highest weight on the last
negative line. The basis gives the norm-one diagonal action and the split diagonal
trace. The full Weyl alternant has the same least distinguished exponent. -/
def HarrisCoefficientExtremalWeightsStatement [FiniteDimensional L W] (hn : 0 < n) : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ (place : I ≃ J),
      ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ V) (wts : Fin m → I → Fin n → ℤ)
      (a : I → Fin n → ℤ),
      (∃ i, wts i C.distinguished j₋ = a C.distinguished j₋) ∧
      (∀ i, a C.distinguished j₋ ≤ wts i C.distinguished j₋) ∧
      (∀ j, j ≠ j₋ → a C.distinguished j₋ < a C.distinguished j) ∧
      (∀ i, D.coefficientLie ρ
        (D.harrisSplitDiagonalLie C place (fun q => if q = some (place C.distinguished, j₋)
          then -1 else 0)) (b i) = -(wts i C.distinguished j₋ : ℂ) • b i) ∧
      (∀ (δ : AlgebraInvolution.Points σ ℝ) (x : I → Fin n → ℂˣ),
        multiplier σ δ = 1 →
        (∀ τ, pointMatrices D C δ τ = Matrix.diagonal (fun j => (x τ j : ℂ))) →
        ∀ i, D.coefficientRepresentation ρ δ (b i) =
          (∏ τ, ∏ j, (x τ j : ℂ) ^ wts i τ j) • b i) ∧
      ∀ x : I → Fin n → ℂˣ,
        harrisSplitDiagonalCoefficientTrace D C ρ x 1 = ∑ i, ∏ τ, ∏ j, (x τ j : ℂ) ^ wts i τ j ∧
        harrisWeylDenominator (fun τ j => (x τ j : ℂ)) * harrisSplitDiagonalCoefficientTrace D C ρ x 1 =
          harrisFullWeylAlternant (fun y => ∏ τ, ∏ j, y τ j ^ a τ j) (fun τ j => (x τ j : ℂ))

end Langlands.Shimura.KottwitzReal
