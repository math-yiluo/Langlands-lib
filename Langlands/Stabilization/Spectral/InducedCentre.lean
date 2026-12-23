import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Trivial action of the ambient split centre at parameter zero -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- The right action on the completed discrete induced space factors through
  the quotient by the full positive split centre of the ambient group. -/
def InducedCentreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M),
    ∀ {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}, X.IsRightAction ρ →
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ y, ρ z y = y

end Langlands.Stabilization.Spectral
