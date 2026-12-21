import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # The central action and separability on induced source spaces -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- A realized induced space is separable. On the part of the ambient split
centre in the kernel of the split character, the normalized action is trivial. -/
def InducedSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M),
    TopologicalSpace.SeparableSpace X.Space ∧
    ∀ {ξ : AdelicGroupPoints F G →* Circle} {Γ : Subgroup (AdelicGroupPoints F G)}
      (Y : X.RealizedAction ξ Γ) (z : AdelicGroupPoints F G),
      z ∈ RestrictionSplitCentre.canonicalSubgroup F G → ξ z = 1 →
      ∀ y, characterTwist Y.ρ ξ z y = y

end Langlands.Stabilization.Spectral
