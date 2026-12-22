import Langlands.Stabilization.Geometric.OrbitalLift
import Langlands.Stabilization.Geometric.CentralTranslates
import Langlands.Stabilization.Geometric.Descent.CentralUnits

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

/-- Removing the rational semisimple factor of a lift of a unipotent
orbital index preserves its integral and measure ratio. This holds for
any choice of the same quotient measure on the normalized lift. -/
def RationalUnipotentRatioStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T) (r : RationalOrbit ζ S)
    {K : Levels (G.component r.i).G}, HyperspecialOutside S K →
    ζ.TrivialOnBoundedOutside S → D.orbital r.orbitalClass ∈ D.Γunip →
    ∀ m : OrbitalLift.QuotientMeasure r.heightPoint,
      let u := r.s⁻¹ * r.x
      (G.component r.i).Unipotent u ∧
      ∃ y : Z.domain S (G.indices S r.i), y.val = G.rationalAt S r.i u ∧
        (∃ m' : OrbitalLift.QuotientMeasure y, HEq m'.ν m.ν) ∧
        ∀ m' : OrbitalLift.QuotientMeasure y, HEq m'.ν m.ν →
          (∀ f : T.space, OrbitalLift.value m' f = OrbitalLift.value m f) ∧
          ∀ a : ℂˣ, r.HasOrbitalRatio D m a ↔ D.OrbitalRatio r.orbitalClass m' a

end Langlands.Stabilization.Geometric
