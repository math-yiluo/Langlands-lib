import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module

/-! # Restriction and pullback of modules on open subsets -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace Langlands.Cohomology.ArtinComparison

namespace Opens

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- Inverse image of opens, restricted to the opens over `U`. -/
abbrev preimageOver (U : Opens Y) : Over U ⥤ Over ((Opens.map p).obj U) :=
  Over.post (Opens.map p)

instance (U : Opens Y) : RepresentablyFlat (preimageOver p U) := by
  constructor
  intro V
  refine @IsCofiltered.mk _ _ ?_ ?_
  · constructor
    · intro W Z
      let T : Over U := Over.mk (homOfLE (inf_le_of_left_le W.right.hom.le) :
        W.right.left ⊓ Z.right.left ⟶ U)
      let g : V ⟶ (preimageOver p U).obj T :=
        Over.homMk (homOfLE (le_inf W.hom.left.le Z.hom.left.le))
      exact ⟨StructuredArrow.mk g,
        StructuredArrow.homMk (Over.homMk (homOfLE inf_le_left)),
        StructuredArrow.homMk (Over.homMk (homOfLE inf_le_right)), trivial⟩
    · intro W Z g h
      refine ⟨W, 𝟙 _, ?_⟩
      ext
      apply Subsingleton.elim
  · exact ⟨StructuredArrow.mk <| show V ⟶ (preimageOver p U).obj (Over.mk (𝟙 U)) from
      Over.homMk V.hom⟩

instance (U : Opens Y) : (preimageOver p U).IsContinuous
    ((Opens.grothendieckTopology Y).over U)
    ((Opens.grothendieckTopology X).over ((Opens.map p).obj U)) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ((coverPreserving_opens_map p).overPost U)

instance (U : Opens Y) : (preimageOver p U).Final :=
  final_of_representablyFlat _

/-- To restrict an open of `X` to `U`, intersect it with `U`. -/
def intersectionOver (U : Opens X) : Opens X ⥤ Over U where
  obj V := Over.mk (homOfLE (inf_le_right : V ⊓ U ≤ U))
  map f := Over.homMk (homOfLE (inf_le_inf_right U f.le))

/-- Intersection with `U` is right adjoint to forgetting the inclusion in `U`. -/
def forgetIntersectionAdjunction (U : Opens X) : Over.forget U ⊣ intersectionOver U where
  unit := { app := fun V ↦ Over.homMk (homOfLE (le_inf le_rfl V.hom.le)) }
  counit := { app := fun _ ↦ homOfLE inf_le_left }

instance (U : Opens X) : (intersectionOver U).IsContinuous
    (Opens.grothendieckTopology X) ((Opens.grothendieckTopology X).over U) :=
  (forgetIntersectionAdjunction U).isContinuous_of_isCocontinuous _ _

end Opens

open SheafOfModules

variable {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Y.Sheaf RingCat.{u}} {R : X.Sheaf RingCat.{u}}
  (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat p).obj R)

local notation "J(" X ")" => Opens.grothendieckTopology X

set_option backward.isDefEq.respectTransparency.types false in
/-- The restriction of a morphism of scalar sheaves to the sites of opens over `U`
and its inverse image. -/
def ringMapOverOpens (U : Opens Y) :
    S.over U ⟶ ((Opens.preimageOver p U).sheafPushforwardContinuous RingCat
      ((J(Y)).over U) ((J(X)).over ((Opens.map p).obj U))).obj
      (R.over ((Opens.map p).obj U)) where
  hom := (Over.forget U).op.whiskerLeft φ.hom

/-- The restriction maps from ambient opens to their intersections with `U`. -/
def intersectionRingMap (S : Y.Sheaf RingCat.{u}) (U : Opens Y) :
    S ⟶ ((Opens.intersectionOver U).sheafPushforwardContinuous RingCat
      (J(Y)) ((J(Y)).over U)).obj (S.over U) where
  hom := Functor.whiskerRight (NatTrans.op (Opens.forgetIntersectionAdjunction U).counit) S.obj

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction of a module to the opens over `U` is left adjoint to the direct
image computed by intersection with `U`. -/
def overIntersectionAdjunction (S : Y.Sheaf RingCat.{u}) (U : Opens Y) :
    overFunctor.{u} S U ⊣ pushforward.{u} (intersectionRingMap S U) := by
  refine pushforwardPushforwardAdj (Opens.forgetIntersectionAdjunction U) (𝟙 _) _ ?_ ?_
  · ext W : 2
    rfl
  · ext W : 2
    change S.obj.map ((Opens.forgetIntersectionAdjunction U).counit.app W.unop.left).op ≫
      S.obj.map ((Over.forget U).map
        ((Opens.forgetIntersectionAdjunction U).unit.app W.unop)).op =
      𝟙 (S.obj.obj (op W.unop.left))
    rw [← S.obj.map_comp, ← op_comp]
    exact congrArg (fun h => S.obj.map h.op)
      ((Opens.forgetIntersectionAdjunction U).left_triangle_components W.unop) |>.trans
      (S.obj.map_id _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Direct image to the ambient opens commutes with the direct image along a
continuous map, when computed over an open and its inverse image. -/
def pushforwardIntersectionIso (U : Opens Y) :
    pushforward.{u} (intersectionRingMap R ((Opens.map p).obj U)) ⋙
        pushforward.{u} (F := Opens.map p) (J := J(Y)) (K := J(X)) φ ≅
      pushforward.{u} (ringMapOverOpens φ U) ⋙ pushforward.{u} (intersectionRingMap S U) := by
  let V := (Opens.map p).obj U
  letI := Functor.isContinuous_comp (Opens.map p) (Opens.intersectionOver V)
    (J(Y)) (J(X)) ((J(X)).over V)
  letI := Functor.isContinuous_comp (Opens.intersectionOver U) (Opens.preimageOver p U)
    (J(Y)) ((J(Y)).over U) ((J(X)).over V)
  refine pushforwardComp φ (intersectionRingMap R V) ≪≫ ?_ ≪≫
    (pushforwardComp (intersectionRingMap S U) (ringMapOverOpens φ U)).symm
  apply pushforwardCongr
  ext W r
  exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE inf_le_left).op) r |>.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Pull back a sheaf of modules and restrict it to the inverse image of `U`,
or first restrict it to `U` and then pull back along the map of restricted sites. -/
def pullbackOverOpensIso (U : Opens Y) :
    pullback.{u} (F := Opens.map p) (J := J(Y)) (K := J(X)) φ ⋙
        overFunctor.{u} R ((Opens.map p).obj U) ≅
      overFunctor.{u} S U ⋙ pullback.{u} (ringMapOverOpens φ U) :=
  Adjunction.leftAdjointCompIso (pullbackPushforwardAdjunction φ)
    (overIntersectionAdjunction R ((Opens.map p).obj U))
    ((overIntersectionAdjunction S U).comp
      (pullbackPushforwardAdjunction (ringMapOverOpens φ U)))
    (pushforwardIntersectionIso φ U)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Transposing a morphism by pullback and direct image commutes with restricting
to `U` and its inverse image. -/
theorem pullbackOverOpens_homEquiv (U : Opens Y) {M : SheafOfModules.{u} S}
    {N : SheafOfModules.{u} R}
    (f : (SheafOfModules.pullback (F := Opens.map p) (J := J(Y)) (K := J(X)) φ).obj M ⟶ N) :
    (pullbackPushforwardAdjunction (ringMapOverOpens φ U)).homEquiv _ _
        ((pullbackOverOpensIso φ U).inv.app M ≫ f.over ((Opens.map p).obj U)) =
      (((pullbackPushforwardAdjunction (F := Opens.map p) (J := J(Y)) (K := J(X)) φ).homEquiv
        M N f).over U) := by
  let V := (Opens.map p).obj U
  let adj := pullbackPushforwardAdjunction.{u} (F := Opens.map p) (J := J(Y)) (K := J(X)) φ
  let restrictX := overIntersectionAdjunction R V
  let restrictY := overIntersectionAdjunction S U
  let adjU := pullbackPushforwardAdjunction.{u} (ringMapOverOpens φ U)
  let leftAdj := adj.comp restrictX
  let rightAdj := restrictY.comp adjU
  let iso := pushforwardIntersectionIso φ U
  let invLeft := (pullbackOverOpensIso φ U).inv
  let g := adj.homEquiv M N f
  have mate := unit_conjugateEquiv leftAdj rightAdj invLeft M
  have hmate : conjugateEquiv leftAdj rightAdj invLeft = iso.hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv adj restrictX rightAdj iso
  rw [hmate] at mate
  apply (restrictY.homEquiv _ _).injective
  change rightAdj.homEquiv _ _ (invLeft.app M ≫ f.over V) =
    restrictY.homEquiv _ _ (g.over U)
  calc
    _ = leftAdj.homEquiv _ _ (f.over V) ≫ iso.hom.app _ := by
      rw [rightAdj.homEquiv_naturality_right, rightAdj.homEquiv_apply,
        ← mate, Category.assoc, ← iso.hom.naturality, ← Category.assoc, ← leftAdj.homEquiv_apply]
    _ = (g ≫ (pushforward.{u} (F := Opens.map p) (J := J(Y)) (K := J(X)) φ).map
          (restrictX.unit.app N)) ≫ iso.hom.app _ := by
      change adj.homEquiv M _ (restrictX.homEquiv _ _ (f.over V)) ≫ _ = _
      have h : restrictX.homEquiv _ _ (f.over V) = f ≫ restrictX.unit.app N :=
        (restrictX.unit.naturality f).symm
      rw [h, adj.homEquiv_naturality_right]
    _ = _ := by
      ext W x
      let i : W.unop ⊓ U ⟶ W.unop := homOfLE inf_le_left
      exact (PresheafOfModules.naturality_apply g.val i.op x).symm

end Langlands.Cohomology.ArtinComparison
