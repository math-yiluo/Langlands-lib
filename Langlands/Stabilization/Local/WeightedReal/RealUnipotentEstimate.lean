import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.TraceFormula.Local.EquisingularJ

/-! # Absolute orbital estimates for real unipotent points -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open Langlands.QuotientIntegration Langlands.TraceFormula.Local
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Unipotence may be tested in an ambient group. Both the orbit and the
neutral centralizer quotient are taken inside the reductive subgroup. -/
def RealUnipotentEstimateStatement
    {J G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine J.X.left]
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [Smooth J.X.hom]
    (j : J ⟶ G) (z : rationalPoints J)
    (C : RealCentralizer (Iso.refl J) z)
    (dj : Measure (rationalPoints J)) [dj.IsHaarMeasure] [dj.IsMulRightInvariant]
    (m : OrbitMeasure dj (neutralPoints C.i)) : Prop :=
  let B := rationalTwist (Iso.refl J)
  let h := (schemeCentralizer J (Iso.refl J) z C.Z C.i C.represents).2.1
  let ρ := m.ν.map (cosetOrbit B z h)
  IsConnectedReductive J → IsClosedSubgroup j → IsUnipotentRational (rationalPoints.map j z) →
    IsFiniteMeasureOnCompacts ρ ∧
      ∀ w : rationalPoints J →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
        (∀ x, ‖(w x : ℂ)‖ = 1) → ∀ L : Set (rationalPoints J), IsCompact L →
        ∀ (f : rationalPoints J → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ L →
          (∀ x, ‖f x‖ ≤ b) →
          let d := weightedOrbit B z h w f
          Integrable d m.ν ∧ (∫ q, ‖d q‖ ∂m.ν) ≤ ρ.real L * b

#check RealUnipotentEstimateStatement

end Langlands.Stabilization.Local.WeightedReal
