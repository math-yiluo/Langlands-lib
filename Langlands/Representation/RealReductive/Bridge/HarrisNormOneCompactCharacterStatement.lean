import Langlands.Representation.RealReductive.Bridge.HarrisNormOneIndexDenominatorStatement
import Langlands.Representation.Archimedean.HermitianExtremalInvariantsStatement
import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.PEL.HarrisRegularEllipticClasses
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal

/-! # The compact Weyl sum for the Harris coefficient -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a b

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

local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)

/-- In the Harris grading and coefficient charts the restricted differential
is irreducible. At regular compact diagonal orders, the sum of the positive
invariant traces divided by the index determinants is the coefficient trace. -/
def HarrisNormOneCompactCharacterStatement [FiniteDimensional L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ (e : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ (I → Matrix (Fin n) (Fin n) ℂ))
    (eL : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I)
    (H : HermitianGrading (S).harishChandraPair),
    (∀ X, (eL X).matrices = e X) →
    e H.element = (fun τ => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) →
    (∀ (g : (harrisSimilitude D C).zeroGroup) X, e ((S).complexAdjoint g X) =
      pointMatrices D C g.val * e X * pointMatrices D C g⁻¹.val) →
    ∀ (V : Type b) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (κ : Representation ℂ (S).maximalCompact V)
      (π : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
      (f : V ≃ₗ[ℂ] ℂ ⊗[L] W),
    (∀ k : (S).maximalCompact, multiplier D.rationalInvolution k.val.val = 1) →
    (∀ k x, f (κ k x) = D.coefficientRepresentation ρ k.val.val (f x)) →
    (∀ X x, f (π X x) = D.coefficientLie ρ (normOneLieInclusion D C (eL X)) (f x)) →
    IsIrreducibleLieRepresentation π ∧
      ∀ η : Representation ℂ (S).maximalCompact (H.plusInvariants π),
        (∀ k x, (η k x).val = κ k x.val) →
        ∀ (d : I → Fin n → ℂˣ) (k : Fin n → (S).maximalCompact),
          (∀ τ, Function.Injective (d τ)) →
          (∀ i τ, pointMatrices D C (k i).val.val τ =
            Matrix.diagonal (harrisDiagonalOrder C (fun τ j => (d τ j : ℂ)) i τ)) →
          (∀ i, LinearMap.det ((1 : Module.End ℂ H.minus) - H.minusAd (k i)) ≠ 0) ∧
          (∑ i, LinearMap.trace ℂ (H.plusInvariants π) (η (k i)) /
            LinearMap.det ((1 : Module.End ℂ H.minus) - H.minusAd (k i))) =
            harrisSplitDiagonalCoefficientTrace D C ρ d 1

end Langlands.RealReductive.Bridge
