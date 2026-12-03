import Langlands.Shimura.Coefficients.SiteInverseImageProduct
import Mathlib.Basic.Countable.Small

/-! # Inverse image of associated sheaves on sites -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.Coefficients.SiteInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [HasBinaryProducts C] [HasBinaryProducts D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J S] [PreservesLimitsOfShape (Discrete WalkingPair) F]
  (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R

variable {L : Sheaf J Mod ⥤ Sheaf S Mod}
  (adj : L ⊣ F.sheafPushforwardContinuous Mod J S)
  {G : Type u} [Group G] (Y : Action C G)

set_option hygiene false in
local notation "Y'" => (F.mapAction G).obj Y

local instance : HasLimitsOfShape (SingleObj G) Mod := ModuleCat.hasLimitsOfShape

/-- The product comparison is equivariant for the two diagonal actions. -/
private def inverseImageInvariantMap (H : Action (Sheaf J Mod) G) :
    (invariantDiagram J Y).obj H ⋙ L ⟶
      (invariantDiagram S Y').obj ((L.mapAction G).obj H) where
  app _ := inverseImageProductMap F R adj Y.V H.V
  naturality _ _ g := by
    change L.map (deckMap J (Y.ρ g⁻¹).asHom H.V ≫
        (productSheaf J Y.V).map (H.ρ g).asHom) ≫ inverseImageProductMap F R adj Y.V H.V =
      inverseImageProductMap F R adj Y.V H.V ≫
        (deckMap S (F.map (Y.ρ g⁻¹).asHom) (L.obj H.V) ≫
          (productSheaf S (F.obj Y.V)).map (L.map (H.ρ g).asHom))
    rw [CategoryTheory.Functor.map_comp, Category.assoc, inverseImageProductMap_natural]
    exact inverseImageProductMap_coverPullback_assoc F R adj (Y.ρ g⁻¹).asHom H.V _

/-- The canonical inverse-image map of associated sheaves, formed using the invariant limit. -/
def inverseImageAssociatedMap :
    associatedFunctor J Y ⋙ L ⟶ (L.mapAction G) ⋙ associatedFunctor S Y' where
  app H := limit.post ((invariantDiagram J Y).obj H) L ≫
    limMap (inverseImageInvariantMap F R adj Y H)
  naturality {H H'} a := by
    apply limit.hom_ext
    intro j
    change L.map (limMap ((invariantDiagram J Y).map a)) ≫
        (limit.post _ L ≫ limMap (inverseImageInvariantMap F R adj Y H')) ≫ limit.π _ j =
      (limit.post _ L ≫ limMap (inverseImageInvariantMap F R adj Y H)) ≫
        limMap ((invariantDiagram S Y').map ((L.mapAction G).map a)) ≫ limit.π _ j
    simp only [Category.assoc, limMap_π, limit.post_π_assoc, limMap_π_assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, limMap_π, CategoryTheory.Functor.map_comp,
      Category.assoc]
    exact congrArg (L.map (limit.π _ j) ≫ ·)
      (inverseImageProductMap_natural F R adj Y.V a.hom)

/-- The invariant inclusion is intertwined by the inverse-image product comparison. -/
@[reassoc] theorem inverseImageAssociatedMap_inclusion (H : Action (Sheaf J Mod) G) :
    (inverseImageAssociatedMap F R adj Y).app H ≫
        inclusion S Y' ((L.mapAction G).obj H) =
      L.map (inclusion J Y H) ≫ inverseImageProductMap F R adj Y.V H.V := by
  change (limit.post _ L ≫ limMap (inverseImageInvariantMap F R adj Y H)) ≫
    limit.π _ (SingleObj.star G) = _
  rw [Category.assoc, limMap_π, limit.post_π_assoc]
  rfl

section Finite

variable [Finite G] [PreservesFiniteLimits L]

local instance : Fintype (Shrink.{0} G) :=
  @Fintype.ofFinite _ (Finite.of_equiv G (equivShrink.{0} G))

local instance : PreservesLimitsOfShape (SingleObj G) L :=
  preservesLimitsOfShape_of_equiv (Shrink.mulEquiv.{0} (α := G)).toSingleObjEquiv L

/-- Finite invariants commute with the inverse image when the product comparison is invertible. -/
theorem isIso_inverseImageAssociatedMap_app (H : Action (Sheaf J Mod) G)
    [IsIso (inverseImageProductMap F R adj Y.V H.V)] :
    IsIso ((inverseImageAssociatedMap F R adj Y).app H) := by
  have : ∀ j, IsIso ((inverseImageInvariantMap F R adj Y H).app j) := fun _ =>
    inferInstanceAs (IsIso (inverseImageProductMap F R adj Y.V H.V))
  have : IsIso (inverseImageInvariantMap F R adj Y H) := NatIso.isIso_of_isIso_app _
  change IsIso (limit.post ((invariantDiagram J Y).obj H) L ≫
    limMap (inverseImageInvariantMap F R adj Y H))
  infer_instance

end Finite

section Constant

variable [HasSheafify J Mod] [HasSheafify S Mod] {t : C}
  (ht : IsTerminal t) (hFt : IsTerminal (F.obj t))

/-- Inverse image of a constant sheaf respects the coefficient action. -/
private def inverseImageConstantActionIso :
    (constantSheaf J Mod).mapAction G ⋙ L.mapAction G ≅ (constantSheaf S Mod).mapAction G :=
  (Functor.mapActionComp G _ _).symm ≪≫
    Functor.mapActionCongr G (inverseImageConstantIso F R adj ht hFt)

omit [HasBinaryProducts C] [HasBinaryProducts D] [PreservesLimitsOfShape (Discrete WalkingPair) F] in
private theorem inverseImageConstantActionIso_hom_hom (M : Action Mod G) :
    ((inverseImageConstantActionIso F R adj ht hFt (G := G)).hom.app M).hom =
      (inverseImageConstantIso F R adj ht hFt).hom.app M.V := by
  simp [inverseImageConstantActionIso]

/-- The comparison for associated sheaves formed from constant coefficients. -/
def inverseImageConstantAssociatedMap :
    constantAssociatedFunctor (R := R) J Y ⋙ L ⟶ constantAssociatedFunctor S Y' :=
  Functor.whiskerLeft ((constantSheaf J Mod).mapAction G)
      (inverseImageAssociatedMap F R adj Y) ≫
    Functor.whiskerRight (inverseImageConstantActionIso F R adj ht hFt (G := G)).hom
      (associatedFunctor S Y')

/-- The constant associated-sheaf comparison on sections over the cover. -/
@[reassoc] theorem inverseImageConstantAssociatedMap_inclusion (M : Action Mod G) :
    (inverseImageConstantAssociatedMap F R adj Y ht hFt).app M ≫
        inclusion S Y' (((constantSheaf S Mod).mapAction G).obj M) =
      L.map (inclusion J Y (((constantSheaf J Mod).mapAction G).obj M)) ≫
        inverseImageProductMap F R adj Y.V ((constantSheaf J Mod).obj M.V) ≫
        (productSheaf S (F.obj Y.V)).map
          ((inverseImageConstantIso F R adj ht hFt).hom.app M.V) := by
  change ((inverseImageAssociatedMap F R adj Y).app _ ≫
    (associatedFunctor S Y').map ((inverseImageConstantActionIso F R adj ht hFt (G := G)).hom.app M)) ≫
      _ = _
  rw [Category.assoc, inclusion_natural, inverseImageAssociatedMap_inclusion_assoc,
    inverseImageConstantActionIso_hom_hom]
  rfl

/-- The constant associated-sheaf comparison is invertible for a finite group whenever the
product comparison is invertible on the constant module sheaf. -/
theorem isIso_inverseImageConstantAssociatedMap_app [Finite G] [PreservesFiniteLimits L]
    (M : Action Mod G)
    [IsIso (inverseImageProductMap F R adj Y.V ((constantSheaf J Mod).obj M.V))] :
    IsIso ((inverseImageConstantAssociatedMap F R adj Y ht hFt).app M) := by
  let E := ((constantSheaf J Mod).mapAction G).obj M
  have hE : IsIso (inverseImageProductMap F R adj Y.V E.V) := by
    change IsIso (inverseImageProductMap F R adj Y.V ((constantSheaf J Mod).obj M.V))
    infer_instance
  have : IsIso ((inverseImageAssociatedMap F R adj Y).app E) :=
    isIso_inverseImageAssociatedMap_app F R adj Y E
  change IsIso ((inverseImageAssociatedMap F R adj Y).app _ ≫
    (associatedFunctor S Y').map ((inverseImageConstantActionIso F R adj ht hFt (G := G)).hom.app M))
  infer_instance

variable {H : Type u} [Group H] {Z : Action C H}
  (φ : H →* G) (a : Z ⟶ (Action.res C φ).obj Y)

/-- Inverse image on the constant associated sheaf commutes with compatible cover and
coefficient maps, including a change of the deck group. -/
@[reassoc] theorem inverseImageConstantAssociatedMap_crossCover
    {M : Action Mod G} {N : Action Mod H} (c : (Action.res Mod φ).obj M ⟶ N) :
    L.map (constantCrossCoverMap J φ a c) ≫
        (inverseImageConstantAssociatedMap F R adj Z ht hFt).app N =
      (inverseImageConstantAssociatedMap F R adj Y ht hFt).app M ≫
        constantCrossCoverMap S φ ((F.mapAction H).map a) c := by
  apply hom_ext S ((F.mapAction H).obj Z)
  dsimp only [constantCrossCoverMap]
  rw [Category.assoc, inverseImageConstantAssociatedMap_inclusion, ← CategoryTheory.Functor.map_comp_assoc]
  erw [crossCoverMap_inclusion]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  erw [inverseImageProductMap_natural_assoc F R adj Z.V ((constantSheaf J Mod).map c.hom)]
  erw [inverseImageProductMap_coverPullback_assoc F R adj a.hom ((constantSheaf J Mod).obj M.V)]
  rw [crossCoverMap_inclusion]
  erw [inverseImageConstantAssociatedMap_inclusion_assoc F R adj Y ht hFt M]
  simp only [Functor.mapAction_map_hom, Functor.mapAction_obj_V, Action.res_obj_V]
  erw [← coverPullback_natural_assoc S (F.map a.hom)
    ((inverseImageConstantIso F R adj ht hFt).hom.app M.V)]
  simp only [← CategoryTheory.Functor.map_comp]
  erw [(inverseImageConstantIso F R adj ht hFt).hom.naturality c.hom]
  rfl

end Constant

end Langlands.Shimura.Coefficients.SiteInverseImage
