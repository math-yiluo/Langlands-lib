import Langlands.Stabilization.Geometric.UnipotentClass
import Langlands.Stabilization.Geometric.UnipotentLifts

/-! # Test interpolation on rational unipotent labels -/

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u t s

namespace Langlands.Stabilization.Geometric

open Descent

/-- A tuple of values on the quotient measures comes from one test if and
only if it respects the orbital ratios on repeated rational labels.
For distinct labels, matching the measured values on a second test space
suffices for linear independence there. -/
def UnipotentInterpolationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (K : ∀ i, Levels (G.component i).G), (∀ i, HyperspecialOutside S (K i)) →
    ∀ {B : Type t} [Finite B] (P : D.UnipotentLifts B),
      (∀ c : B → ℂ, (∃ f : T.space, ∀ b, OrbitalLift.value (P.measure b) f = c b) ↔
        ∀ b b', (P.rep b).unipotentFactorClass = (P.rep b').unipotentFactorClass →
          c b / (P.ratio b : ℂ) = c b' / (P.ratio b' : ℂ)) ∧
      (Function.Injective (fun b => (P.rep b).unipotentFactorClass) →
        ∀ {X : Type s} (J : B → X → ℂ),
          (∀ f : T.space, ∃ d, ∀ b, J b d = OrbitalLift.value (P.measure b) f) →
            LinearIndependent ℂ J)

end Langlands.Stabilization.Geometric
