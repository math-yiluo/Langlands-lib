import Langlands.Stabilization.Geometric.UnipotentClass
import Langlands.Stabilization.Geometric.UnipotentRationalLabels

/-! # Rational labels for the elliptic unipotent orbital basis -/

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- Rational unipotent elements admit orbital representatives. At a
hyperspecial outside level the elliptic unipotent basis is indexed by
the rationally represented local classes, including the component tag. -/
def UnipotentLabelEquivalenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T),
    (∀ (i : G.Index) (x : (G.component i).points), (G.component i).Unipotent x →
      ∃ a : RationalOrbit ζ S, a.s = 1 ∧
        (⟨a.i, a.x⟩ : Σ j, (G.component j).points) = ⟨i, x⟩ ∧
        D.orbital a.orbitalClass ∈ D.Γunip) ∧
    ∀ K : ∀ i, Levels (G.component i).G, (∀ i, HyperspecialOutside S (K i)) →
      ∃ E : ↥D.ΓellUnip ≃ ↥(G.rationalUnipotentLabels S), ∀ e : ↥D.ΓellUnip,
        (∃ a : RationalOrbit ζ S, a.s = 1 ∧ D.orbital a.orbitalClass = e.val) ∧
        ∀ a : RationalOrbit ζ S, D.orbital a.orbitalClass = e.val →
          (E e).val = a.unipotentFactorClass

end Langlands.Stabilization.Geometric
