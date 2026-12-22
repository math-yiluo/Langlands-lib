import Langlands.Stabilization.Geometric.Descent.RationalOrbit
import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # The central unit relating two representatives of a unipotent label -/

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- Two rational orbits over the same unipotent orbital index have the
same component. Exactly one rational central unit carries the first
semisimple part to the second. Their unipotent factors are conjugate in
the height domain, and every local translation between the representatives
is the diagonal image of that unit. -/
def UnipotentUnitFibreStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
    (K : ∀ i, Levels (G.component i).G), (∀ i, HyperspecialOutside S (K i)) →
    ∀ a b : RationalOrbit ζ S, D.orbital a.orbitalClass ∈ D.Γunip →
      D.orbital a.orbitalClass = D.orbital b.orbitalClass →
    let j := G.indices S a.i
    let k := G.indices S b.i
    let carries := fun (t : Z.Points S) (h : G.ComponentPoints S j) =>
      (⟨k, G.rationalAt S b.i b.x⟩ : G.Points S) =
        ⟨j, Z.embedAt S j t * MulAut.conj h (G.rationalAt S a.i a.x)⟩
    a.i = b.i ∧
    ∃! z : centralUnits S (Z.embed a.i) (K a.i),
      (⟨b.i, b.s⟩ : Σ i, (G.component i).points) =
        ⟨a.i, rationalPoints.map (Z.embed a.i) z.val * a.s⟩ ∧
      (∃ h : Z.domain S j, carries (Z.rationalAt S z.val) h.val ∧
        (⟨k, G.rationalAt S b.i (b.s⁻¹ * b.x)⟩ : G.Points S) =
          ⟨j, MulAut.conj h.val (G.rationalAt S a.i (a.s⁻¹ * a.x))⟩) ∧
      ∀ t h, carries t h → t = Z.rationalAt S z.val

end Langlands.Stabilization.Geometric
