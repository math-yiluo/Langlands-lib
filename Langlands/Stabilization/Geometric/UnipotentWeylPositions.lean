import Langlands.Stabilization.Geometric.UnipotentPositionOrbits

/-! Relative Weyl groups in Levi positions and outer actions on Weyl orbits of flags. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u t v

namespace Langlands.Stabilization.Geometric

namespace LeviWeylAction

/-- Weyl transport of a Levi with a datum, using the relative group to
compare translates above the marked Levi. -/
structure Transport (W : LeviWeylAction.{u}) (B : MarkedAction.{u})
    (e : W.relative.group ≃* B.group) (P : Type t) where
  move : W.levis.group →* Equiv.Perm P
  point : P
  forget : P → W.levis.space
  projection : ∀ g, forget (move g point) = g • W.levis.point
  datum : ∀ g : W.levis.stab, move g point = point ↔ e (W.project g) • B.point = B.point

namespace Transport

variable {W : LeviWeylAction.{u}} {B : MarkedAction.{u}} {e : W.relative.group ≃* B.group}
    {P : Type t} (D : W.Transport B e P)

def orbit : PositionOrbit W.levis P where
  G := W.levis.group
  send := MonoidHom.id _
  onto := Function.surjective_id
  place g := D.move g D.point
  cancel a b c := by simp only [map_mul, Equiv.Perm.mul_apply, (D.move a).injective.eq_iff]
  projects g h := by
    change g • W.levis.point = _
    rw [← D.projection, h, D.projection, one_smul]

def fibre : D.orbit.Fibre B :=
  PositionOrbit.Fibre.ofQuotient
    (D := D.orbit) (B := B) (e.toMonoidHom.comp W.project)
    (e.surjective.comp W.onto) (by
      intro s
      change D.move s.val D.point = D.move 1 D.point ↔ _
      rw [map_one]
      exact D.datum s)

end Transport
end LeviWeylAction

namespace LeviPairOrbit

/-- Index the Levis in a fixed endoscopic group. The outer group acts on
their Weyl orbits. Each element admits a permutation above it. -/
structure FlagAction (X : LeviPairOrbit.{u}) (P : Type t) where
  index : X.prime.levis.space ↪ P
  project : X.prime.levis.space → X.outer.space
  marked : project X.prime.levis.point = X.outer.point
  invariant : ∀ (g : X.prime.levis.group) x, project (g • x) = project x
  reflects : ∀ x, project x = X.outer.point → x ∈ MulAction.orbit X.prime.levis.group X.prime.levis.point
  lifts : ∀ a : X.outer.group, ∃ f : Equiv.Perm X.prime.levis.space, ∀ x, project (f x) = a • project x

namespace FlagAction

variable {X : LeviPairOrbit.{u}} {P : Type t} (D : X.FlagAction P)

/-- The group of all compatible lifts. -/
def liftsGroup : Subgroup (Equiv.Perm X.prime.levis.space × X.outer.group) where
  carrier := {s | ∀ x, D.project (s.1 x) = s.2 • D.project x}
  mul_mem' {s t} hs ht x := by
    change D.project (s.1 (t.1 x)) = (s.2 * t.2) • D.project x
    rw [hs,ht,mul_smul]
  one_mem' x := (one_smul X.outer.group (D.project x)).symm
  inv_mem' {s} hs x := by
    change D.project (s.1.symm x) = (s.2)⁻¹ • D.project x
    rw [eq_inv_smul_iff, ← hs, Equiv.apply_symm_apply]

def send : D.liftsGroup →* X.outer.group := (MonoidHom.snd _ _).comp D.liftsGroup.subtype

theorem onto : Function.Surjective D.send := by
  intro a
  obtain ⟨f,hf⟩ := D.lifts a
  exact ⟨⟨(f,a),hf⟩,rfl⟩

def orbit : PositionOrbit X.outer P where
  G := D.liftsGroup
  send := D.send
  onto := D.onto
  place s := D.index (s.val.1 X.prime.levis.point)
  cancel a b c := by
    simp only [D.index.injective.eq_iff, Subgroup.coe_mul, Prod.fst_mul, Equiv.Perm.mul_apply,
      a.val.1.injective.eq_iff]
  projects s h := by
    have he : s.val.1 X.prime.levis.point = X.prime.levis.point := D.index.injective h
    change s.val.2 • X.outer.point = _
    rw [← D.marked, ← s.property, he]

def weyl : X.prime.levis.group →* D.orbit.fixing where
  toFun g := ⟨⟨(MulAction.toPermHom _ _ g,1),fun x =>
    (D.invariant g x).trans (one_smul X.outer.group _).symm⟩,one_smul _ _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (map_one (MulAction.toPermHom _ _)) rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (map_mul (MulAction.toPermHom _ _) g h) (one_mul _).symm

def fibre : D.orbit.Fibre X.prime.levis :=
  PositionOrbit.Fibre.ofSubgroup (D := D.orbit) (B := X.prime.levis) D.weyl
    (fun g => D.index.injective.eq_iff) (by
      intro s
      let t : D.liftsGroup := s.val
      have ha : t.val.2 • X.outer.point = X.outer.point := s.property
      have he : D.project (t.val.1 X.prime.levis.point) = X.outer.point := by
        rw [t.property,D.marked,ha]
      obtain ⟨g,hg⟩ := D.reflects _ he
      exact ⟨g,congrArg D.index hg.symm⟩)

theorem range_orbit : Set.range D.orbit.place =
    D.index '' {x | D.project x ∈ MulAction.orbit X.outer.group X.outer.point} := by
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    let t : D.liftsGroup := s
    refine ⟨t.val.1 X.prime.levis.point, ⟨t.val.2,?_⟩, rfl⟩
    rw [t.property,D.marked]
  · rintro ⟨x,⟨a,ha⟩,rfl⟩
    obtain ⟨f,hf⟩ := D.lifts a
    have he : D.project (f.symm x) = X.outer.point := by
      change a • X.outer.point = D.project x at ha
      apply smul_left_cancel a
      rw [← hf, Equiv.apply_symm_apply, ha]
    obtain ⟨g,hg⟩ := D.reflects _ he
    let s : D.orbit.G := (⟨(f,a),hf⟩ : D.liftsGroup)
    refine ⟨s * (D.weyl g).val, ?_⟩
    change D.index (f (g • X.prime.levis.point)) = D.index x
    exact congrArg D.index ((congrArg f hg).trans (f.apply_symm_apply x))

end FlagAction
end LeviPairOrbit

namespace LeviOrbitFamily

variable (E : LeviOrbitFamily.{u,t})

/-- Transport on both position spaces with disjointness tested before
making any choices of orbit representatives. -/
structure Actions (P Q : Type v) where
  levi : ∀ b, (E.inner b).Transport (E.ambient b).relative (E.relative b) P
  flag : ∀ z : E.Extension, (E.pair z.1 z.2).FlagAction Q
  separate : ∀ i j g h, (levi i).move g (levi i).point = (levi j).move h (levi j).point → i = j
  distinguish : ∀ i j x y,
    (flag i).project x ∈ MulAction.orbit (E.pair i.1 i.2).outer.group (E.pair i.1 i.2).outer.point →
    (flag j).project y ∈ MulAction.orbit (E.pair j.1 j.2).outer.group (E.pair j.1 j.2).outer.point →
    (flag i).index x = (flag j).index y → i = j

namespace Actions

variable {E} {P Q : Type v} (D : E.Actions P Q)

def products : PositionOrbit.Family (fun i => (E.inner i).levis)
    (fun i => (E.ambient i).relative) P where
  orbit i := (D.levi i).orbit
  fibre i := (D.levi i).fibre
  disjoint := D.separate

def flags : PositionOrbit.Family (fun i : E.Extension => (E.pair i.1 i.2).outer)
    (fun i => (E.pair i.1 i.2).prime.levis) Q where
  orbit i := (D.flag i).orbit
  fibre i := (D.flag i).fibre
  disjoint i j g h he := by
    have hi : (D.flag i).orbit.place g ∈ Set.range (D.flag i).orbit.place := ⟨g,rfl⟩
    have hj : (D.flag j).orbit.place h ∈ Set.range (D.flag j).orbit.place := ⟨h,rfl⟩
    rw [(D.flag i).range_orbit] at hi
    rw [(D.flag j).range_orbit] at hj
    obtain ⟨x,hx,hxe⟩ := hi
    obtain ⟨y,hy,hye⟩ := hj
    exact D.distinguish i j x y hx hy (hxe.trans (he.trans hye.symm))

def productIndex : E.LeviPositions ↪ P := D.products.index

def flagIndex : E.GroupPositions ↪ Q := D.flags.index

theorem product_mem (x : P) : x ∈ Set.range D.productIndex ↔
    ∃ i g, (D.levi i).move g (D.levi i).point = x := by
  rw [productIndex,D.products.range_index,Set.mem_iUnion]
  rfl

theorem flag_mem (x : Q) : x ∈ Set.range D.flagIndex ↔
    ∃ i : E.Extension, ∃ y,
      (D.flag i).project y ∈ MulAction.orbit (E.pair i.1 i.2).outer.group (E.pair i.1 i.2).outer.point ∧
      (D.flag i).index y = x := by
  rw [flagIndex,D.flags.range_index,Set.mem_iUnion]
  apply exists_congr
  intro i
  change x ∈ Set.range (D.flag i).orbit.place ↔ _
  rw [(D.flag i).range_orbit]
  rfl

end Actions
end LeviOrbitFamily
end Langlands.Stabilization.Geometric
