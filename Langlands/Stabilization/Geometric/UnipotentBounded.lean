import Langlands.Stabilization.Geometric.Descent.RationalOrbit

/-! # Compact containment of unipotent elements at finite places -/

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Local compact containment, and boundedness of the rational unipotent
factor outside any set of places containing the infinite ones. -/
def UnipotentBoundedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ (v : FinitePlace F) (C : Component (AtPlace F (.inr v))) (x : C.points),
      C.Unipotent x →
        letI := C.pointTopology
        ∃ K : Subgroup C.points, IsCompact (K : Set C.points) ∧ x ∈ K) ∧
    ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {S : Finset (Place F)} (a : Descent.RationalOrbit ζ S) (V : Finset (Place F)),
      (∀ w : InfinitePlace F, Sum.inl w ∈ V) → G.BoundedOutside V a.i (a.s⁻¹ * a.x)

end Langlands.Stabilization.Geometric
