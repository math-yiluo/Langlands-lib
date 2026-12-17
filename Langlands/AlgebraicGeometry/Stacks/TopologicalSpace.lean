import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Topological points of groupoid-valued stacks -/

universe u v

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite Topology
open CategoryTheory.Pseudofunctor.CoGrothendieck
open CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace Langlands.AlgebraicGeometry.Stacks

variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})

/-- Points in all the test schemes, before identification. -/
abbrev MarkedPoint := Σ X : ∫ᶜ F, X.base.left

/-- Identify a point with its image under a map of test objects. In groupoid fibres
such a map comes with an isomorphism to the pulled-back object. -/
inductive PointRelation : MarkedPoint F → MarkedPoint F → Prop
  | ofHom {X Y : ∫ᶜ F} (f : X ⟶ Y) (x : X.base.left) :
      PointRelation ⟨X, x⟩ ⟨Y, f.base.left x⟩

/-- Topological colimit over all test schemes with an object of `F`. -/
abbrev Points := Quot (PointRelation F)

variable {F} {G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}

/-- Map from a test scheme into the space of points. -/
def pointOf (X : ∫ᶜ F) (x : X.base.left) : Points F := Quot.mk _ ⟨X, x⟩

lemma pointOf_map {X Y : ∫ᶜ F} (f : X ⟶ Y) (x : X.base.left) :
    pointOf X x = pointOf Y (f.base.left x) :=
  Quot.sound (PointRelation.ofHom f x)

lemma pointOf_iso {T : Over S} {ξ η : F.obj (.mk (op T))} (e : ξ ≅ η) (x : T.left) :
    pointOf (F := F) ⟨T, ξ⟩ x = pointOf (F := F) ⟨T, η⟩ x :=
  pointOf_map (X := ⟨T, ξ⟩) (Y := ⟨T, η⟩)
    ⟨𝟙 T, e.hom ≫ (F.mapId ⟨op T⟩).inv.toNatTrans.app η⟩ x

lemma pointOf_pullback {T U : Over S} (f : U ⟶ T) (ξ : F.obj (.mk (op T))) (x : U.left) :
    pointOf (F := F) ⟨U, (F.map f.op.toLoc).toFunctor.obj ξ⟩ x =
      pointOf (F := F) ⟨T, ξ⟩ (f.left x) :=
  pointOf_map (X := ⟨U, _⟩) (Y := ⟨T, ξ⟩) ⟨f, 𝟙 _⟩ x

@[elab_as_elim]
lemma points_induction {motive : Points F → Prop} (p : Points F)
    (h : ∀ (X : ∫ᶜ F) (x : X.base.left), motive (pointOf X x)) : motive p :=
  Quot.inductionOn p fun ⟨X, x⟩ => h X x

@[fun_prop]
lemma continuous_pointOf (X : ∫ᶜ F) : Continuous (pointOf X) :=
  continuous_quot_mk.comp continuous_sigmaMk

lemma isClosed_points_iff {Z : Set (Points F)} :
    IsClosed Z ↔ ∀ X : ∫ᶜ F, IsClosed (pointOf X ⁻¹' Z) :=
  (isQuotientMap_quot_mk.isCoinducing.isClosed_preimage (s := Z)).symm.trans isClosed_sigma_iff

lemma continuous_points_iff {Y : Type v} [TopologicalSpace Y] {f : Points F → Y} :
    Continuous f ↔ ∀ X : ∫ᶜ F, Continuous (f ∘ pointOf X) :=
  isQuotientMap_quot_mk.continuous_iff.trans continuous_sigma_iff

/-- The structural map to the base scheme on topological points. -/
def pointsToBase (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) : Points F → S :=
  Quot.lift (fun p : MarkedPoint F => p.1.base.hom p.2) (by
    rintro _ _ ⟨f, x⟩
    dsimp only
    rw [← Scheme.Hom.comp_apply, Over.w])

@[simp]
lemma pointsToBase_pointOf (X : ∫ᶜ F) (x : X.base.left) :
    pointsToBase F (pointOf X x) = X.base.hom x := rfl

@[fun_prop]
lemma continuous_pointsToBase : Continuous (pointsToBase F) :=
  continuous_points_iff.mpr fun X => X.base.hom.continuous

/-- A morphism of stacks sends a test point to the image object over the same scheme. -/
def pointsMap (α : Pseudofunctor.StrongTrans F G) : Points F → Points G :=
  Quot.lift (fun p : MarkedPoint F => pointOf ((Pseudofunctor.CoGrothendieck.map α).obj p.1) p.2)
    (by
      rintro _ _ ⟨f, x⟩
      exact pointOf_map ((Pseudofunctor.CoGrothendieck.map α).map f) x)

@[simp]
lemma pointsMap_pointOf (α : Pseudofunctor.StrongTrans F G) (X : ∫ᶜ F) (x : X.base.left) :
    pointsMap α (pointOf X x) = pointOf ((Pseudofunctor.CoGrothendieck.map α).obj X) x := rfl

@[fun_prop]
lemma continuous_pointsMap (α : Pseudofunctor.StrongTrans F G) : Continuous (pointsMap α) :=
  continuous_points_iff.mpr fun X => continuous_pointOf ((Pseudofunctor.CoGrothendieck.map α).obj X)

lemma pointsMap_id : pointsMap (𝟙 F) = id := by
  funext p
  induction p using points_induction
  rfl

lemma pointsMap_comp (α : Pseudofunctor.StrongTrans F G) (β : Pseudofunctor.StrongTrans G H) :
    pointsMap (α.vcomp β) = pointsMap β ∘ pointsMap α := by
  funext p
  induction p using points_induction
  rfl

lemma pointsToBase_comp (α : Pseudofunctor.StrongTrans F G) :
    pointsToBase G ∘ pointsMap α = pointsToBase F := by
  funext p
  induction p using points_induction
  rfl

lemma isHomeomorph_pointsMap_iff (α : Pseudofunctor.StrongTrans F G) :
    IsHomeomorph (pointsMap α) ↔ IsClosedMap (pointsMap α) ∧ Function.Bijective (pointsMap α) := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective, and_iff_right (continuous_pointsMap α)]

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise equivalences induce homeomorphisms. Choices of inverse images
are needed only object by object, since a single lifted arrow suffices to
identify points in the quotient. -/
lemma isHomeomorph_pointsMap_of_equivalence (α : Pseudofunctor.StrongTrans F G)
    (h : ∀ T : Over S, (α.app (.mk (op T))).toFunctor.IsEquivalence) :
    IsHomeomorph (pointsMap α) := by
  let A (T : Over S) := (α.app (.mk (op T))).toFunctor
  let L (X : ∫ᶜ G) : ∫ᶜ F := ⟨X.base, (A X.base).objPreimage X.fiber⟩
  have e (X : ∫ᶜ G) : (A X.base).obj (L X).fiber ≅ X.fiber :=
    (A X.base).objObjPreimageIso X.fiber
  let g : Points G → Points F := Quot.lift
    (fun p : MarkedPoint G => pointOf (L p.1) p.2) (by
      intro a b r
      cases r with
      | @ofHom X Y f x =>
        let i := (Cat.Hom.toNatIso (α.naturality f.base.op.toLoc)).app (L Y).fiber
        let k : L X ⟶ L Y := ⟨f.base, (A X.base).preimage
          ((e X).hom ≫ f.fiber ≫ (G.map f.base.op.toLoc).toFunctor.map (e Y).inv ≫ i.inv)⟩
        exact pointOf_map k x)
  refine isHomeomorph_iff_exists_inverse.mpr ⟨continuous_pointsMap α, g, ?_, ?_, ?_⟩
  · intro p
    induction p using points_induction with
    | h X x =>
      exact pointOf_iso ((A X.base).preimageIso ((A X.base).objObjPreimageIso
        ((A X.base).obj X.fiber))) x
  · intro p
    induction p using points_induction with
    | h X x => exact pointOf_iso (e X) x
  · exact continuous_points_iff.mpr fun X => continuous_pointOf (L X)

end Langlands.AlgebraicGeometry.Stacks
