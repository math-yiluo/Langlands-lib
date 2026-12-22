import Langlands.Stabilization.Geometric.OrbitalLift

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] GeometricTests.partTopology

/-- Central translation preserves the quotient measure and multiplies
both the orbital integral and its ratio to the basis by the inverse
central character. The same measure works for every test and ratio. -/
def OrbitalRatioTranslateStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    (T : GeometricTests ζ S) {j : G.Indices S} {x : Z.domain S j}
    (m : OrbitalLift.QuotientMeasure x) (t : Z.Points S),
    let k : Z.domain S j := ⟨Z.embedAt S j t, T.center_mem j t⟩
    ∃ m' : OrbitalLift.QuotientMeasure (k * x), HEq m'.ν m.ν ∧
      (∀ f : T.space, OrbitalLift.value m' f = (ζ.onPlaces S t : ℂ)⁻¹ * OrbitalLift.value m f) ∧
      ∀ (D : DistributionBasis ζ S T) (c : ζ.OrbitalClass S) (a : ℂˣ),
        D.OrbitalRatio c m a ↔ D.OrbitalRatio c m' ((ζ.onPlaces S t)⁻¹ * a)

end Langlands.Stabilization.Geometric
