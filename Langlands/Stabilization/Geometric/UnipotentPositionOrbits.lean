import Langlands.Stabilization.Geometric.UnipotentOrbitPositions

/-! Orbit coordinates for positions above a marked orbit. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u t v w

namespace Langlands.Stabilization.Geometric

/-- An orbit of positions lying over the orbit of `A.point`. Only translations
of the marked position are used, so the action need not extend to all of `P`. -/
structure PositionOrbit (A : MarkedAction.{u}) (P : Type t) where
  G : Type u
  [grp : Group G]
  send : G →* A.group
  onto : Function.Surjective send
  place : G → P
  cancel : ∀ a b c, place (a * b) = place (a * c) ↔ place b = place c
  projects : ∀ g, place g = place 1 → send g • A.point = A.point

attribute [instance] PositionOrbit.grp

namespace PositionOrbit

variable {A B : MarkedAction.{u}} {P : Type t}

/-- Obtain the orbit from an action on a space of representatives and a
faithful indexing of its elements. -/
def ofAction {G : Type u} [Group G] {Z : Type v} [MulAction G Z]
    (send : G →* A.group) (onto : Function.Surjective send) (x : Z) (index : Z ↪ P)
    (h : ∀ g : G, g • x = x → send g • A.point = A.point) :
    PositionOrbit A P where
  G := G
  send := send
  onto := onto
  place g := index (g • x)
  cancel a b c := by simp only [mul_smul, index.injective.eq_iff, smul_left_cancel_iff]
  projects g he := h g (by simpa using index.injective he)

variable (D : PositionOrbit A P)

theorem same (g h : D.G) :
    D.place g = D.place h ↔ D.place (h⁻¹ * g) = D.place 1 := by
  simpa only [inv_mul_cancel] using (D.cancel h⁻¹ g h).symm

theorem project_eq {g h : D.G} (he : D.place g = D.place h) :
    D.send g • A.point = D.send h • A.point := by
  have e := D.projects _ ((D.same g h).mp he)
  rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at e

abbrev fixing := A.stab.comap D.send

/-- Representatives in the fibre of `A.point`. In particular `move` need
not split a group quotient by a homomorphism. -/
structure Fibre (D : PositionOrbit A P) (B : MarkedAction.{u}) where
  move : B.group → D.fixing
  same : ∀ g h, D.place (move g) = D.place (move h) ↔ g • B.point = h • B.point
  covers : ∀ s : D.fixing, ∃ g, D.place s = D.place (move g)

namespace Fibre

variable {D}

/-- A quotient of the stabilizer, with the correct inverse image of the
second stabilizer, determines the entire fibre. -/
def ofQuotient (π : D.fixing →* B.group) (onto : Function.Surjective π)
    (h : ∀ s : D.fixing, D.place s = D.place 1 ↔ π s • B.point = B.point) :
    D.Fibre B := by
  choose f hf using onto
  have hs (a b : D.fixing) : D.place a = D.place b ↔ π a • B.point = π b • B.point := by
    rw [D.same]
    change D.place ↑(b⁻¹ * a) = D.place 1 ↔ _
    rw [h, map_mul, map_inv, mul_smul, inv_smul_eq_iff]
  refine ⟨f, fun a b => ?_, fun s => ⟨π s, ?_⟩⟩
  · rw [hs,hf,hf]
  · rw [hs,hf]

/-- A subgroup acting transitively in the fibre suffices even when
the whole stabilizer need not map to the second group. -/
def ofSubgroup (ι : B.group →* D.fixing)
    (h : ∀ g, D.place (ι g) = D.place 1 ↔ g • B.point = B.point)
    (ht : ∀ s : D.fixing, ∃ g, D.place s = D.place (ι g)) :
    D.Fibre B where
  move := ι
  same g k := by
    rw [D.same]
    change D.place ↑((ι k)⁻¹ * ι g) = D.place 1 ↔ _
    rw [← map_inv, ← map_mul, h, mul_smul, inv_smul_eq_iff]
  covers := ht

end Fibre

private theorem exists_lift (a : A.Orbit) : ∃ g, D.send g • A.point = a.val := by
  obtain ⟨h, he⟩ := a.property
  obtain ⟨g, rfl⟩ := D.onto h
  exact ⟨g,he⟩

def lift (a : A.Orbit) : D.G := (D.exists_lift a).choose

theorem lift_spec (a : A.Orbit) : D.send (D.lift a) • A.point = a.val :=
  (D.exists_lift a).choose_spec

namespace Fibre

variable {D} (C : D.Fibre B)

private def rep (b : B.Orbit) : B.group := (MulAction.mem_orbit_iff.mp b.property).choose

private theorem rep_spec (b : B.Orbit) : rep b • B.point = b.val :=
  (MulAction.mem_orbit_iff.mp b.property).choose_spec

def translate (x : A.Orbit × B.Orbit) : D.G := D.lift x.1 * C.move (rep x.2)

theorem base (x : A.Orbit × B.Orbit) : D.send (C.translate x) • A.point = x.1.val := by
  have he : D.send (C.move (rep x.2)) • A.point = A.point := (C.move (rep x.2)).property
  rw [translate, map_mul, mul_smul, he, D.lift_spec]

/-- Coordinates indexed by the two actual orbits. -/
def index : A.Orbit × B.Orbit ↪ P where
  toFun x := D.place (C.translate x)
  inj' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ he
    have ha : a = a' := Subtype.ext <| (C.base (a,b)).symm.trans <|
      (D.project_eq he).trans (C.base (a',b'))
    subst a'
    change D.place (D.lift a * C.move (rep b)) = D.place (D.lift a * C.move (rep b')) at he
    rw [D.cancel, C.same, rep_spec, rep_spec] at he
    exact Prod.ext rfl (Subtype.ext he)

theorem range_index : Set.range C.index = Set.range D.place := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨C.translate x,rfl⟩
  · rintro ⟨g,rfl⟩
    let a : A.Orbit := ⟨D.send g • A.point, MulAction.mem_orbit _ _⟩
    have he : D.send ((D.lift a)⁻¹ * g) • A.point = A.point := by
      rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff,D.lift_spec]
    let s : D.fixing := ⟨(D.lift a)⁻¹ * g, he⟩
    obtain ⟨k,hk⟩ := C.covers s
    let b : B.Orbit := ⟨k • B.point, MulAction.mem_orbit _ _⟩
    refine ⟨(a,b),?_⟩
    change D.place (D.lift a * C.move (rep b)) = D.place g
    have hs : D.place (C.move (rep b)) = D.place s :=
      ((C.same _ k).mpr (rep_spec b)).trans hk.symm
    have hh := (D.cancel (D.lift a) _ _).mpr hs
    simpa only [s,mul_inv_cancel_left] using hh

def equiv : A.Orbit × B.Orbit ≃ ↥(Set.range D.place) := by
  rw [← C.range_index]
  exact Equiv.ofInjective _ C.index.injective

end Fibre

variable {I : Type w} {U V : I → MarkedAction.{u}}

/-- Orbits with distinct class indices have no common position. -/
structure Family (U V : I → MarkedAction.{u}) (P : Type t) where
  orbit : ∀ i, PositionOrbit (U i) P
  fibre : ∀ i, (orbit i).Fibre (V i)
  disjoint : ∀ i j g h, (orbit i).place g = (orbit j).place h → i = j

namespace Family

variable (D : Family U V P)

def index : (Σ i, (U i).Orbit × (V i).Orbit) ↪ P where
  toFun x := (D.fibre x.1).index x.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hi := D.disjoint i j ((D.fibre i).translate x) ((D.fibre j).translate y) he
    subst j
    exact congrArg (Sigma.mk i) ((D.fibre i).index.injective he)

theorem range_index : Set.range D.index = ⋃ i, Set.range (D.orbit i).place := by
  ext y
  simp only [Set.mem_iUnion, ← Fibre.range_index (D.fibre _), Set.mem_range]
  constructor
  · rintro ⟨⟨i,x⟩,rfl⟩
    exact ⟨i,x,rfl⟩
  · rintro ⟨i,x,rfl⟩
    exact ⟨⟨i,x⟩,rfl⟩

end Family
end PositionOrbit
end Langlands.Stabilization.Geometric
