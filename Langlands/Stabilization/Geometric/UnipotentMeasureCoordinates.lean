import Langlands.Stabilization.Geometric.UnipotentLifts
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates
import Langlands.Stabilization.Geometric.UnipotentResidual

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- On the identity part, projecting a family of orbital measures amounts
to evaluating their weighted sum on all tests. The second equivalence gives
the specialization to the elliptic coefficient vector. -/
def UnipotentMeasureCoordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type t} [Fintype B]
    (P : D.UnipotentLifts B) (a : B → ℂ) (p : ζ.Part S), ζ.IsUnipotentPart S p →
    (∀ d : D.U p,
      (∀ f : T.space, d.val f = ∑ b, a b * OrbitalLift.value (P.measure b) f) ↔
        ∀ j, (D.A p).repr d j = ∑ b, a b * P.coord ⟨p, j⟩ b) ∧
    (∀ C : CoefficientFamilies.{u,v,w,r} D,
      (∀ f : T.space, (C.ellipticVector p).val f = ∑ b, a b * OrbitalLift.value (P.measure b) f) ↔
        ∀ γ ∈ D.Γunip, P.ProjectsAt C a γ)

end Langlands.Stabilization.Geometric
