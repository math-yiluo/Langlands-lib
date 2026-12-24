import Langlands.Stabilization.Spectral.InducingTargets
import Langlands.Stabilization.Spectral.ProperRemainder

/-! # The proper family from a geometric twist -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

/-- Choose one source for each rational conjugacy class of proper Levi images
and a compatible target for every regular twisted class. -/
def GeometricFamilyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A},
    HasCommonIwasawa D → LeviHeight.IsGeometricTwist B.θ → Continuous B.ω →
    (∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω x = 1) →
    ∃ κ : Type, Nonempty (ProperFamily D B κ)

end Langlands.Stabilization.Spectral
