import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness
import Langlands.Stabilization.Geometric.RationalUnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.PairLevels

/-! # Meeting the outside levels on the unipotent part -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- Positive powers on unipotent elements, the open subgroup test at a
finite place and its application to the full Jordan pair in (2.6). -/
def UnipotentOutsideStatement : Prop :=
  (∀ {k : Type u} [Field k] [CharZero k] (C : Component k) (x y : C.points)
    (n : ℕ), 0 < n → C.Unipotent x → C.Unipotent y →
      (C.Unipotent (x ^ n) ∧ (IsConj (x ^ n) (y ^ n) ↔ IsConj x y))) ∧
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ (v : FinitePlace F) (C : Component (AtPlace F (.inr v)))
      (R : Finset C.points), (∀ x, C.Unipotent x → ∃ y ∈ R, IsConj y x) →
      ∀ (x : C.points), C.Unipotent x →
        letI := C.pointTopology
        ∀ K : Subgroup C.points, IsOpen (K : Set C.points) →
          ∃ n : ℕ, 0 < n ∧ IsConj x (x ^ n) ∧ x ^ n ∈ K) ∧
    ∀ {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
      {S : Finset (Place F)} {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
      (a : RationalOrbit ζ S) (K : Levels (G.component a.i).G),
      D.orbital a.orbitalClass ∈ D.Γunip → HyperspecialOutside S K →
      ∀ V : Finset (Place F), Nonempty (G.UnipotentRepresentatives V) →
      (∀ v ∉ S, v ∉ V → localSection a.x v ∈ K v) →
      (∀ v : V, v.val ∉ S →
        ((G.localGroup v.val).component (G.indices V a.i v)).Unipotent
          (G.rationalAt V a.i (a.s⁻¹ * a.x) v)) →
      (∀ v : V, v.val ∉ S →
        IsOpen (K v.val : Set (PlaceGroupPoints F (G.component a.i).G v.val))) →
      a.pair.Meets S K

end Langlands.Stabilization.Geometric
