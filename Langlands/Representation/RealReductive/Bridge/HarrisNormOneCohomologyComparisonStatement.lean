import Langlands.Representation.RealReductive.Bridge.HarrisNormOnePairStatement
import Langlands.Representation.RealReductive.Cohomology
import Langlands.Shimura.PEL.HarrisKottwitzSplitCharacter

/-! # Comparison of the Harris and norm-one cohomology -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h b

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

local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "Q" => harrisUnitaryStabilizerPair n I C.distinguished
local notation "ι" => harrisNormOnePairInclusion D C

/-- Relative cohomology and Euler–Poincaré characteristics agree after splitting
out the positive scalars and identifying the norm-one pair and coefficient actions. -/
def HarrisNormOneCohomologyComparisonStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (P : RealRepresentation.{u,v,w,h} D C)
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ),
    IsIrreducibleCoefficient D ρ →
    KottwitzReal.HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ →
    KottwitzReal.HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹ →
    ∀ (eK : (S).maximalCompact ≃* harrisUnitaryCompact n I C.distinguished)
      (eL : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I),
    (∀ X, X ∈ (S).kAlgebra ↔ eL X ∈ (Q).kAlgebra) →
    (∀ k X, eL ((S).harishChandraPair.ad k X) = (Q).ad (eK k) (eL X)) →
    ∀ {V : Type h} {F : Type b} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
      (κV : Representation ℂ (S).maximalCompact V)
      (dV : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
      (κF : Representation ℂ (S).maximalCompact F)
      (dF : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
      (v : V ≃ₗ[ℂ] P.finitePart.toSubmodule) (f : F ≃ₗ[ℂ] ℂ ⊗[L] W),
    (∀ k x, v (κV k x) = P.compactAction ((ι).groupHom (eK k)) (v x)) →
    (∀ X x, v (dV X x) = P.lie ((ι).lieHom (eL X)) (v x)) →
    (∀ k x, f (κF k x) = D.coefficientKRepresentation C ρ ((ι).groupHom (eK k)) (f x)) →
    (∀ X x, f (dF X x) = D.coefficientLie ρ ((ι).lieHom (eL X)) (f x)) →
    (∀ q : ℕ, Nonempty (relativeCohomology D C ρ P q ≃ₗ[ℂ]
      (S).cohomologyWithCoefficients κV dV κF dF q)) ∧
    eulerPoincare D C ρ P = (S).eulerPoincare κV dV κF dF

end Langlands.RealReductive.Bridge
