import Langlands.Global.AdelicEisensteinRightTranslation
import Langlands.Global.AdelicEisensteinConvolutionIdentity
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # The imaginary right actions on completed discrete induction -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

/-- Arthur's normalized induction at `iν`, on the fixed Hilbert space of the
parabolic `X`. The section already contains the square root of the modulus.
The integral on a vector is a Bochner integral with respect to adelic Haar measure. -/
structure IsImaginaryInducedAction {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space) :
    Prop where
  norm : ∀ ν y h, ‖ρ ν y h‖ = ‖h‖
  continuous : ∀ h, Continuous (fun z : (Fin X.n → ℝ) × AdelicGroupPoints F G =>
    ρ (X.e z.1) z.2 h)
  translate : ∀ {v h}, X.IsForm v → X.Represents h v → ∀ ν y,
    X.Represents (ρ ν y h) (X.hK.parameterRightAction (imaginaryParameter F X.P ν) y v)
  average : ∀ {v h}, X.IsForm v → X.Represents h v → ∀ ν (φ : AdelicGroupPoints F G → ℂ),
    Continuous φ → HasCompactSupport φ →
    X.Represents (∫ y, φ y • (ρ ν y h : X.Space) ∂Measure.haar)
      (X.hK.inducedConvolution (imaginaryParameter F X.P ν) φ v)

/-- The full imaginary family exists. Its action at the origin agrees with
every realization of the proper-Levi right action on the same completion. -/
def ImaginaryInducedActionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M),
    (∃ ρ, IsImaginaryInducedAction X ρ) ∧
    ∀ ρ, IsImaginaryInducedAction X ρ →
      X.IsRightAction (ρ 0) ∧ ∀ σ, X.IsRightAction σ → ρ 0 = σ

end Langlands.Global
