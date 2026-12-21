import Langlands.Stabilization.Geometric.DistributionBasis

/-! # Unipotent representatives of orbital classes modulo a central torus -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- The orbital part of the unipotent basis is characterized by the existence of
an actual unipotent representative. Translating a conjugate of such a point by
the common torus preserves unipotence exactly for the identity translation. -/
def UnipotentOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T),
    let unip := fun (j : G.Indices S) (x : G.ComponentPoints S j) =>
      ∀ v : S, ((G.localGroup v.val).component (j v)).Unipotent (x v)
    (∀ c : ζ.OrbitalClass S, D.orbital c ∈ D.Γunip ↔
      ∃ (j : G.Indices S) (x : Z.domain S j),
        (⟨j, x.val⟩ : G.Points S) ∈ c.val ∧ unip j x.val) ∧
    (∀ (j : G.Indices S) (x : G.ComponentPoints S j), unip j x →
      ∀ (z : Z.Points S) (h : G.ComponentPoints S j),
        unip j (Z.embedAt S j z * MulAut.conj h x) ↔ z = 1)

end Langlands.Stabilization.Geometric
