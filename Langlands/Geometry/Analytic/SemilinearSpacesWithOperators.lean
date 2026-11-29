import Langlands.Geometry.Analytic.SemilinearEquivariantEtaleSite
import Langlands.Geometry.Analytic.SpacesWithOperators
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Analytic spaces with varying ground fields and operator groups -/

noncomputable section

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CategoryTheory Langlands.Topology

/-- A Hausdorff analytic space with a continuous semilinear action of its
topological operator group. -/
structure SpaceWithOperators where
  group : TopologicalGroup.{z}
  space : SemilinearGSpace.{u, v} group.carrier

namespace SpaceWithOperators

/-- A continuous homomorphism of operator groups and an analytic map that
intertwines the actions along it. -/
@[ext]
structure Hom (Y X : SpaceWithOperators.{u, v, z}) where
  groupHom : Y.group ⟶ X.group
  hom : Y.space.obj.V ⟶ X.space.obj.V
  comm : ∀ h : Y.group, (Y.space.obj.ρ h).asHom ≫ hom =
    hom ≫ (X.space.obj.ρ (groupHom h)).asHom

instance : Category (SpaceWithOperators.{u, v, z}) where
  Hom := Hom
  id X := ⟨𝟙 X.group, 𝟙 X.space.obj.V, fun _ => by simp⟩
  comp f g :=
    { groupHom := f.groupHom ≫ g.groupHom
      hom := f.hom ≫ g.hom
      comm h := by rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]; rfl }
  id_comp f := Hom.ext (Category.id_comp f.groupHom) (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.groupHom) (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.groupHom g.groupHom h.groupHom)
    (Category.assoc f.hom g.hom h.hom)

@[ext]
theorem hom_ext {Y X : SpaceWithOperators.{u, v, z}} {f g : Y ⟶ X}
    (hgroup : f.groupHom = g.groupHom) (hhom : f.hom = g.hom) : f = g :=
  Hom.ext hgroup hhom

@[simp]
theorem id_groupHom (X : SpaceWithOperators.{u, v, z}) :
    Hom.groupHom (𝟙 X) = 𝟙 X.group := rfl

@[simp]
theorem id_hom (X : SpaceWithOperators.{u, v, z}) :
    Hom.hom (𝟙 X) = 𝟙 X.space.obj.V := rfl

@[simp]
theorem comp_groupHom {Z Y X : SpaceWithOperators.{u, v, z}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    (f ≫ g).groupHom = f.groupHom ≫ g.groupHom := rfl

@[simp]
theorem comp_hom {Z Y X : SpaceWithOperators.{u, v, z}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Retain the topological operator group and the continuous group homomorphism. -/
@[simps]
def toTopologicalGroup : SpaceWithOperators.{u, v, z} ⥤ TopologicalGroup.{z} where
  obj X := X.group
  map f := f.groupHom

/-- Retain the ground field and analytic space and the full field-changing
analytic morphism. -/
@[simps]
def forget : SpaceWithOperators.{u, v, z} ⥤ SpaceOverField.{u, v} where
  obj X := X.space.obj.V
  map f := f.hom

/-- Regard a fixed-group equivariant map as an operator morphism over the
identity of the group. -/
@[simps]
def ofGSpace (G : TopologicalGroup.{z}) :
    SemilinearGSpace.{u, v} G.carrier ⥤ SpaceWithOperators.{u, v, z} where
  obj X := ⟨G, X⟩
  map f := ⟨𝟙 G, f.hom.hom, f.hom.comm⟩

theorem isHomLift_iff {Y X : SpaceWithOperators.{u, v, z}} (ν : Y.group ⟶ X.group)
    (f : Y ⟶ X) : toTopologicalGroup.IsHomLift ν f ↔ f.groupHom = ν :=
  ⟨fun h => (@IsHomLift.eq_of_isHomLift _ _ _ _ toTopologicalGroup Y X ν f h).symm,
    fun h => by
      subst h
      exact IsHomLift.map toTopologicalGroup f⟩

theorem ofGSpace_comp_toTopologicalGroup (G : TopologicalGroup.{z}) :
    ofGSpace.{u, v} G ⋙ toTopologicalGroup = (Functor.const _).obj G := rfl

/-- The inclusion of fixed-group actions into the fibre over the group. -/
def ofGSpaceToFiber (G : TopologicalGroup.{z}) :
    SemilinearGSpace.{u, v} G.carrier ⥤ Functor.Fiber toTopologicalGroup.{u, v, z} G :=
  Functor.Fiber.inducedFunctor (ofGSpace_comp_toTopologicalGroup G)

@[simp]
theorem ofGSpaceToFiber_comp_inclusion (G : TopologicalGroup.{z}) :
    ofGSpaceToFiber.{u, v} G ⋙ Functor.Fiber.fiberInclusion = ofGSpace G := rfl

private theorem fiber_groupHom {G : TopologicalGroup.{z}}
    {X Y : SemilinearGSpace.{u, v} G.carrier}
    (f : (ofGSpaceToFiber G).obj X ⟶ (ofGSpaceToFiber G).obj Y) :
    f.val.groupHom = 𝟙 G :=
  (isHomLift_iff (𝟙 G) f.val).1 f.property

/-- A fibre arrow recovers its equivariant map by retaining its analytic
component and using the identity group component. -/
def ofGSpaceToFiberFullyFaithful (G : TopologicalGroup.{z}) :
    (ofGSpaceToFiber.{u, v} G).FullyFaithful where
  preimage f := ObjectProperty.homMk
    { hom := f.val.hom
      comm := fun g => (f.val.comm g).trans (by rw [fiber_groupHom f]; rfl) }
  map_preimage f := Subtype.ext (hom_ext (fiber_groupHom f).symm rfl)
  preimage_map f := ObjectProperty.hom_ext _ (Action.Hom.ext rfl)

theorem ofGSpaceToFiber_obj_surjective (G : TopologicalGroup.{z}) :
    Function.Surjective (ofGSpaceToFiber.{u, v} G).obj := by
  rintro ⟨⟨H, X⟩, h⟩
  change H = G at h
  subst H
  exact ⟨X, rfl⟩

instance (G : TopologicalGroup.{z}) : (ofGSpaceToFiber.{u, v} G).IsEquivalence where
  full := (ofGSpaceToFiberFullyFaithful G).full
  faithful := (ofGSpaceToFiberFullyFaithful G).faithful
  essSurj := Functor.essSurj_of_surj (ofGSpaceToFiber_obj_surjective G)

/-- Berkovich's `G-𝒜n` is the fibre over the topological group `G`. -/
def fiberEquivalence (G : TopologicalGroup.{z}) :
    SemilinearGSpace.{u, v} G.carrier ≌ Functor.Fiber toTopologicalGroup.{u, v, z} G :=
  (ofGSpaceToFiber G).asEquivalence

/-- Restrict the action along a continuous homomorphism. -/
abbrev resObj (X : SpaceWithOperators.{u, v, z}) {H : TopologicalGroup.{z}}
    (ν : H ⟶ X.group) : SpaceWithOperators.{u, v, z} :=
  ⟨H, (SemilinearGSpace.res ν).obj X.space⟩

/-- The restriction arrow keeps the identity of the analytic space. -/
@[simps]
def resLift (X : SpaceWithOperators.{u, v, z}) {H : TopologicalGroup.{z}}
    (ν : H ⟶ X.group) : resObj X ν ⟶ X where
  groupHom := ν
  hom := 𝟙 X.space.obj.V
  comm _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The restriction arrow is strongly cartesian over its group homomorphism. -/
instance isStronglyCartesian_resLift (X : SpaceWithOperators.{u, v, z})
    {H : TopologicalGroup.{z}} (ν : H ⟶ X.group) :
    toTopologicalGroup.IsStronglyCartesian ν (resLift X ν) where
  toIsHomLift := (isHomLift_iff ν (resLift X ν)).2 rfl
  universal_property' {Y} g f hf := by
    have hfg : f.groupHom = g ≫ ν := (isHomLift_iff (g ≫ ν) f).1 hf
    let lift : Y ⟶ resObj X ν :=
      { groupHom := g
        hom := f.hom
        comm := fun h => (f.comm h).trans (by rw [hfg]; rfl) }
    refine ⟨lift, ⟨(isHomLift_iff g lift).2 rfl, hom_ext hfg.symm (Category.comp_id _)⟩, ?_⟩
    rintro other ⟨hgroup, hcomp⟩
    exact hom_ext ((isHomLift_iff g other).1 hgroup)
      ((Category.comp_id other.hom).symm.trans (congrArg Hom.hom hcomp))

/-- Analytic spaces with operators form a fibred category over topological
groups. -/
instance : toTopologicalGroup.{u, v, z}.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X _ ν =>
    ⟨resObj X ν, resLift X ν, isStronglyCartesian_resLift X ν⟩

/-- Act by conjugation on the operator group and by the given automorphism
on the analytic space. -/
@[simps]
def conjugation (X : SpaceWithOperators.{u, v, z}) (g : X.group) : X ⟶ X where
  groupHom := TopologicalGroup.conj g
  hom := (X.space.obj.ρ g).asHom
  comm h := by
    rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, TopologicalGroup.conj_apply,
      inv_mul_cancel_right]

theorem conjugation_one (X : SpaceWithOperators.{u, v, z}) : conjugation X 1 = 𝟙 X :=
  hom_ext (TopologicalGroup.hom_ext fun x => by simp) (congrArg End.asHom (Action.ρ_one _))

theorem conjugation_mul (X : SpaceWithOperators.{u, v, z}) (g h : X.group) :
    conjugation X (g * h) = conjugation X h ≫ conjugation X g :=
  hom_ext (TopologicalGroup.hom_ext fun x => by simp [mul_assoc])
    (congrArg End.asHom (map_mul X.space.obj.ρ g h))

/-- The action on the analytic space extends to an action by automorphisms
of the space with operators. -/
def conjugationAction (X : SpaceWithOperators.{u, v, z}) : X.group →* Aut X :=
  Action.ρAut
    { V := X
      ρ :=
        { toFun := fun g => End.of (conjugation X g)
          map_one' := congrArg End.of (conjugation_one X)
          map_mul' := fun g h => congrArg End.of (conjugation_mul X g h) } }

@[simp]
theorem conjugationAction_hom (X : SpaceWithOperators.{u, v, z}) (g : X.group) :
    (conjugationAction X g).asIso.hom = conjugation X g := rfl

/-- Berkovich's arrow `a : X(G_d) ⟶ X(G)` in Example 1.1.3. -/
abbrev discreteLift (X : SpaceWithOperators.{u, v, z}) :
    resObj X (TopologicalGroup.fromDiscrete X.group) ⟶ X :=
  resLift X (TopologicalGroup.fromDiscrete X.group)

/-- The space with the same field and analytic space and the trivial group
of operators. -/
abbrev underlying (X : SpaceWithOperators.{u, v, z}) : SpaceWithOperators.{u, v, z} :=
  resObj X (1 : TopologicalGroup.trivial.carrier →ₜ* X.group.carrier)

/-- Berkovich's arrow `b : X({1}) ⟶ X(G)` in Example 1.1.3. -/
abbrev underlyingLift (X : SpaceWithOperators.{u, v, z}) : underlying X ⟶ X :=
  resLift X (1 : TopologicalGroup.trivial.carrier →ₜ* X.group.carrier)

end SpaceWithOperators

end Langlands.Analytic.SpaceOverField
