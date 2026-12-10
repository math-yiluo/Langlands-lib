import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Representation.RealReductive.HarishChandraModule

/-! # The finite-dimensional Harris coefficient on the norm-one group -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- The restricted algebraic coefficient admits a finite-dimensional Hilbert
realization. Its Harish-Chandra space is the whole representation space. -/
def HarrisNormOneCoefficientStatement [FiniteDimensional L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let R := harrisSimilitude D C
  let S := harrisNormOneRealReductive D C
  ∃ (V : HilbertRepresentation.{w,0} R.zeroGroup) (e : V.Space ≃ₗ[ℂ] ℂ ⊗[L] W),
    FiniteDimensional ℂ V.Space ∧
    (∀ g x, e (V.action g x) = D.coefficientRepresentation ρ g.val (e x)) ∧
    harishChandraSpace S V.toFrechet = ⊤ ∧
    ∃ (κ : Representation ℂ S.maximalCompact (harishChandraSpace S V.toFrechet))
      (dV : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S V.toFrechet)),
      IsHarishChandraModuleOf S V.toFrechet κ dV

end Langlands.RealReductive.Bridge
