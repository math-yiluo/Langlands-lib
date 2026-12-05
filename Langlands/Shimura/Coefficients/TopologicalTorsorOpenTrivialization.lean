import Langlands.Shimura.Coefficients.TopologicalTorsorOpenSections
import Mathlib.Topology.Sheaves.Functors
import Langlands.Topology.ConstantModuleSheaf
import Langlands.Topology.LocallyConstant.SubOpenImage

/-! # The constant sheaf on an open with a covering section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology ContinuousMap
open Langlands.Cohomology.ArtinComparison Langlands.Topology TopCat.LocalHomeomorphOver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {X : TopCat.{0}} {G : Type} [Group G] (Y : Action X.LocalHomeomorphOver G)
  (O : Opens X)

set_option hygiene false in
local notation "W" => (opensInclusion X).obj O
set_option hygiene false in
local notation "Z" => Y.V ⨯ W
set_option hygiene false in
local notation "pr" => (prod.snd : Z ⟶ W)
set_option hygiene false in
local notation "fst" => (prod.fst : Z ⟶ Y.V)
set_option hygiene false in
local notation "J" => topology X

variable (R : Type) [CommRing R] (M : Action (ModuleCat.{0} R) G)
  (hY : FibresSimplyTransitive Y) (hs : Function.Surjective Y.V.hom)
  (s : C(O, (Z).left)) (h : (pr).left ∘ s = id)

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "A" => (constantAssociatedFunctor J Y).obj M
set_option hygiene false in
local notation "JX" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "JO" => Opens.grothendieckTopology (TopCat.of O)
set_option hygiene false in
local notation "k" => O.isOpenEmbedding.functor
set_option hygiene false in
local notation "WX(" V ")" => (opensInclusion X).obj ((k).obj V)

private instance : HasSheafify J Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence JX J (opensInclusion X)

private def sectionOver : W ⟶ Z :=
  MorphismProperty.Over.homMk (TopCat.ofHom s) (by
    ext x
    have he : (pr).left (s x) = x := congrFun h x
    have hw := ConcreteCategory.congr_hom (MorphismProperty.Over.w pr) (s x)
    exact hw.symm.trans (congrArg (fun y => (W).hom y) he))

private def sectionOnSubOpen (V : Opens O) : WX(V) ⟶ Y.V ⨯ WX(V) :=
  prod.lift ((opensInclusion X).map (homOfLE (subOpenImage_le O V)) ≫ sectionOver Y O s h ≫ fst)
    (𝟙 WX(V))

private theorem sectionOnSubOpen_proj (V : Opens O) :
    (prod.snd : Y.V ⨯ WX(V) ⟶ WX(V)).left ∘ (sectionOnSubOpen Y O s h V).left = id := by
  have e : sectionOnSubOpen Y O s h V ≫ prod.snd = 𝟙 WX(V) := prod.lift_snd _ _
  funext x
  exact ConcreteCategory.congr_hom (congrArg (fun a : WX(V) ⟶ WX(V) => a.left) e) x

private theorem sectionOnSubOpen_natural {V V' : Opens O} (f : V ⟶ V') :
    sectionOnSubOpen Y O s h V ≫ prod.map (𝟙 Y.V) ((opensInclusion X).map ((k).map f)) =
      (opensInclusion X).map ((k).map f) ≫ sectionOnSubOpen Y O s h V' := by
  have e : (opensInclusion X).map ((k).map f) ≫ (opensInclusion X).map (homOfLE (subOpenImage_le O V')) =
      (opensInclusion X).map (homOfLE (subOpenImage_le O V)) :=
    ((opensInclusion X).map_comp _ _).symm.trans
      (congrArg (fun g => (opensInclusion X).map g) (Subsingleton.elim _ _))
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, Category.comp_id,
      sectionOnSubOpen, prod.lift_fst]
    simp only [← Category.assoc, e]
  · simp only [Category.assoc, prod.map_snd, sectionOnSubOpen,
      prod.lift_snd, prod.lift_snd_assoc, Category.id_comp, Category.comp_id]

private def openSectionIso (V : Opens O) :
    (A).obj.obj (op WX(V)) ≅ ModuleCat.of R (LocallyConstant V M.V) :=
  topologicalAssociatedSectionsTrivialization Y ((k).obj V) R M hY hs
    (sectionOnSubOpen Y O s h V).left.hom (sectionOnSubOpen_proj Y O s h V) ≪≫
      (subOpenLocallyConstantEquiv O V R M.V).toModuleIso

/-- A section of a topological covering torsor makes its associated coefficient sheaf
constant on the given open. The isomorphism evaluates along the restricted section
on each smaller open, so it is an isomorphism of sheaves. -/
def topologicalAssociatedRestrictionConstantIso :
    (O.isOpenEmbedding.sheafPullback Mod).obj ((opensSheafEquiv X Mod).inverse.obj A) ≅
      (constantSheaf JO Mod).obj M.V := by
  let E := TopCat.constantModuleSheafIso (TopCat.of O) R M.V
  refine (fullyFaithfulSheafToPresheaf JO Mod).preimageIso ?_ ≪≫ E.symm
  refine NatIso.ofComponents (fun V => openSectionIso Y O R M hY hs s h V.unop) ?_
  intro V' V f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply LocallyConstant.ext
  intro x
  let b := (opensInclusion X).map ((k).map f.unop)
  let tV := sectionOnSubOpen Y O s h V.unop
  let tV' := sectionOnSubOpen Y O s h V'.unop
  change constantAssociatedSectionFunction R Y M WX(V.unop) ((A).obj.map b.op t)
      (tV.left (subOpenImageHomeomorph O V.unop x)) =
    constantAssociatedSectionFunction R Y M WX(V'.unop) t
      (tV'.left (subOpenImageHomeomorph O V'.unop ((Opens.toTopCat (TopCat.of O)).map f.unop x)))
  rw [constantAssociatedSectionFunction_restrict]
  congr 1
  have he := ConcreteCategory.congr_hom (congrArg (fun g => g.left)
    (sectionOnSubOpen_natural Y O s h f.unop)) (subOpenImageHomeomorph O V.unop x)
  change (prod.map (𝟙 Y.V) b).left (tV.left (subOpenImageHomeomorph O V.unop x)) =
    tV'.left (b.left (subOpenImageHomeomorph O V.unop x)) at he
  rw [he]
  congr 1

end Langlands.Shimura.Coefficients
