import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Shimura.Unitary.HarrisDistinguishedLieFactor

/-! # The distinguished factor of a regular Harris coefficient -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra
open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

open scoped Classical in
/-- The differential of the real algebraic coefficient is covariant. When the coefficient is
absolutely irreducible of regular highest weight, its distinguished restrictions to an
irreducible regular Lie coefficient separate the vectors of the scalar extension. -/
def CMHarrisRegularCoefficientFactorStatement : Prop :=
  Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (ρ.act (AlgebraicClosure K))) → AlgebraInvolution.IsRegularHighestWeight n ρ →
  ∀ [Algebra K ℂ]
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)),
    IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ →
    (∀ (k : harrisKInfinity n (E →+* ℝ) C.distinguished) X w,
      cmHarrisRealCoefficientRep D C ρ k (σ X w) =
        σ (harrisAd n (E →+* ℝ) C.distinguished k X) (cmHarrisRealCoefficientRep D C ρ k w)) ∧
    ∃ (Fc : Type) (_ : AddCommGroup Fc) (_ : Module ℂ Fc) (_ : FiniteDimensional ℂ Fc)
      (σF : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ Fc),
      IsIrreducibleLieRepresentation σF ∧ HasRegularHighestWeight n σF ∧
      ∀ w : ℂ ⊗[K] W, w ≠ 0 → ∃ T : (ℂ ⊗[K] W) →ₗ[ℂ] Fc, T w ≠ 0 ∧
        ∀ Y u, T (σ (harrisDistinguishedLie C.distinguished Y) u) = σF Y (T u)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
