import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Stabilization.Geometric.DistributionBasis

/-! # From bounded rational representatives to orbital basis elements -/

noncomputable section

universe u

open Langlands.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

theorem GlobalCentralTorus.rationalAt_mem_domain (Z : GlobalCentralTorus G)
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S) {i : G.Index} {x : (G.component i).points}
    (hx : G.BoundedOutside S i x) : G.rationalAt S i x ∈ Z.domain S (G.indices S i) := by
  have key : ∀ (j : G.Index) (hj : G.indices S j = G.indices S i),
      G.rationalAt S i x ∈ (hj ▸ Z.componentDomain S j : Subgroup (G.ComponentPoints S (G.indices S i))) := by
    intro j hj
    obtain rfl : j = i := G.oneToOne S hS hj
    change G.height S j (G.rationalAt S j x) ∈ Z.heightImage j
    rw [G.height_rationalAt_eq_one hx]
    exact one_mem _
  exact key _ (G.onto S _).choose_spec

theorem GlobalCentralTorus.mem_orbit (Z : GlobalCentralTorus G)
    (H : ∀ j : G.Indices S, Subgroup (G.ComponentPoints S j))
    (j : G.Indices S) (x : G.ComponentPoints S j) :
    (⟨j, x⟩ : G.Points S) ∈ Z.orbit H j x := by
  refine ⟨1, 1, ?_⟩
  simp

theorem DistributionBasis.invariant_ne_zero {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T) (b : D.Γ) : D.invariant b ≠ 0 := by
  intro h
  exact (D.A b.1).ne_zero b.2 (Subtype.ext h)

namespace Descent

/-- A rational representative and its semisimple part together with the local
conditions for indexing a distribution by their orbits. -/
structure RationalOrbit (ζ : Z.Character) (S : Finset (Place F)) where
  arch : ∀ w : InfinitePlace F, Sum.inl w ∈ S
  i : G.Index
  x : (G.component i).points
  s : (G.component i).points
  jordan : (G.component i).HasSemisimplePart x s
  atPlaces : ∀ v : S, ((G.localGroup v.val).component (G.indices S i v)).HasSemisimplePart
    (G.rationalAt S i x v) (G.rationalAt S i s v)
  bounded : G.BoundedOutside S i x
  boundedSS : G.BoundedOutside S i s
  stabilizer : ∀ z : Z.Points S, (∃ h : Z.domain S (G.indices S i),
    Z.embedAt S (G.indices S i) z * G.rationalAt S i s =
      MulAut.conj (h : G.ComponentPoints S (G.indices S i)) (G.rationalAt S i s)) → ζ.onPlaces S z = 1

namespace RationalOrbit

variable (a : RationalOrbit ζ S)

/-- The semisimple support class determined by the chosen lift. -/
def semisimpleClass : ζ.SS S :=
  ⟨Z.orbit (Z.domain S) (G.indices S a.i) (G.rationalAt S a.i a.s),
    G.indices S a.i, ⟨_, Z.rationalAt_mem_domain a.arch a.boundedSS⟩,
    rfl, fun v => (a.atPlaces v).1, a.stabilizer⟩

/-- The orbital class, with conjugators in the height domain. -/
def orbitalClass : ζ.OrbitalClass S :=
  ⟨Z.orbit (Z.domain S) (G.indices S a.i) (G.rationalAt S a.i a.x),
    a.semisimpleClass, G.indices S a.i, ⟨_, Z.rationalAt_mem_domain a.arch a.bounded⟩,
    ⟨_, Z.rationalAt_mem_domain a.arch a.boundedSS⟩, rfl, rfl, a.atPlaces⟩

theorem mem_semisimpleClass :
    (⟨G.indices S a.i, G.rationalAt S a.i a.s⟩ : G.Points S) ∈ a.semisimpleClass.val :=
  Z.mem_orbit (Z.domain S) _ _

theorem mem_orbitalClass :
    (⟨G.indices S a.i, G.rationalAt S a.i a.x⟩ : G.Points S) ∈ a.orbitalClass.val :=
  Z.mem_orbit (Z.domain S) _ _

theorem isGlobalElliptic (he : (G.component a.i).Elliptic a.s) :
    GlobalCentralTorus.IsGlobalElliptic G S a.orbitalClass.val :=
  ⟨a.i, a.x, a.s, a.jordan, he, a.mem_orbitalClass, a.bounded⟩

variable {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

theorem mem_Γell (he : (G.component a.i).Elliptic a.s) :
    D.orbital a.orbitalClass ∈ D.Γell :=
  ⟨a.orbitalClass, a.isGlobalElliptic he, rfl⟩

theorem vanishes_off_orbit (f : T.space)
    (hf : Disjoint (T.support f) a.orbitalClass.val) :
    D.invariant (D.orbital a.orbitalClass) f = 0 :=
  D.orbitalSupport _ f hf

end RationalOrbit
end Descent
end Langlands.Stabilization.Geometric
