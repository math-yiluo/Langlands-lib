import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Orbital measures of arbitrary real twisted points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The neutral quotient gives a nonzero invariant orbital measure finite on compact sets.
The bound for unitary twists uses the mass of the support set for that same normalization. -/
def RealOrbitalMassStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (p : rationalPoints G) (C : RealCentralizer θ p)
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints C.i)) : Prop :=
  let B := rationalTwist θ
  let h := (schemeCentralizer G θ p C.Z C.i C.represents).2.1
  let ρ := m.ν.map (cosetOrbit B p h)
  IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    ρ ≠ 0 ∧ IsFiniteMeasureOnCompacts ρ ∧ (∀ x, MeasurePreserving (B.conj x) ρ ρ) ∧
      ∀ w : rationalPoints G →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
        (∀ x, ‖(w x : ℂ)‖ = 1) → ∀ L : Set (rationalPoints G), IsCompact L →
        ∀ (f : rationalPoints G → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ L →
          (∀ x, ‖f x‖ ≤ b) →
          let d := weightedOrbit B p h w f
          Integrable d m.ν ∧ (∫ q, ‖d q‖ ∂m.ν) ≤ ρ.real L * b

#check RealOrbitalMassStatement

end Langlands.Stabilization.Local.WeightedReal
