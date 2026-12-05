import Langlands.Cohomology.ArtinComparison.TopologicalTorsor
import Langlands.Shimura.Coefficients.TopologicalAssociatedSections
import Langlands.Topology.LocalHomeomorphOpenProduct
import Langlands.Topology.TorsorCoveringMap
import Langlands.Topology.TorsorLocallyConstantSections

/-! # Evaluation of associated sections on opens trivializing a topological torsor -/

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

/-- The deck action on the domain of the product with an open. -/
abbrev productDeckAction : MulAction G (Z).left where
  smul := productDeckPoint Y W
  one_smul := productDeckPoint_one Y W
  mul_smul := productDeckPoint_mul Y W

local instance : MulAction G (Z).left := productDeckAction Y O

/-- The deck transformations of the product with an open are continuous. -/
theorem productDeckActionContinuous : ContinuousConstSMul G (Z).left where
  continuous_const_smul g := (prod.map (Y.ρ g).asHom (𝟙 W)).left.hom.continuous

local instance : ContinuousConstSMul G (Z).left := productDeckActionContinuous Y O

@[simp] theorem productDeckAction_fst (g : G) (x : (Z).left) :
    (fst).left (g • x) = (Y.ρ g).asHom.left ((fst).left x) :=
  ConcreteCategory.congr_hom (congrArg (fun a => a.left) (prod.map_fst (Y.ρ g).asHom (𝟙 W))) x

@[simp] theorem productDeckAction_snd (g : G) (x : (Z).left) : (pr).left (g • x) = (pr).left x := by
  change (prod.map (Y.ρ g).asHom (𝟙 W) ≫ pr).left x = (pr).left x
  rw [prod.map_snd, Category.comp_id]

/-- The two projections from the product with an open agree after projection to the base. -/
theorem productOpenProjection_eq (x : (Z).left) :
    Y.V.hom ((fst).left x) = (W).hom ((pr).left x) :=
  (ConcreteCategory.congr_hom (MorphismProperty.Over.w fst) x).trans
    (ConcreteCategory.congr_hom (MorphismProperty.Over.w pr) x).symm

private theorem productOpenPoint_ext {x y : (Z).left} (h : (fst).left x = (fst).left y) : x = y := by
  apply (productOpenPreimageHomeomorph Y.V O).injective
  apply Subtype.ext
  simpa only [productOpenPreimageHomeomorph_val] using h

/-- Surjectivity persists when the topological torsor is restricted to an open. -/
theorem productOpenProjection_surjective (hs : Function.Surjective Y.V.hom) :
    Function.Surjective (pr).left := by
  intro a
  obtain ⟨z, hz⟩ := hs ((W).hom a)
  have hzO : Y.V.hom z ∈ O := by
    rw [hz]
    exact (id (α := O) a).property
  let x := (productOpenPreimageHomeomorph Y.V O).symm ⟨z, hzO⟩
  refine ⟨x, ?_⟩
  have he : (fst).left x = z := by
    rw [← productOpenPreimageHomeomorph_val]
    exact congrArg Subtype.val ((productOpenPreimageHomeomorph Y.V O).apply_symm_apply _)
  change id (α := O) ((pr).left x) = id (α := O) a
  apply Subtype.ext
  change (W).hom ((pr).left x) = (W).hom a
  rw [← productOpenProjection_eq Y O, he, hz]

/-- The deck action is free and transitive in the fibres over the open. -/
theorem productOpenProjection_fibresSimplyTransitive (hY : FibresSimplyTransitive Y)
    (x y : (Z).left) (hxy : (pr).left x = (pr).left y) : ∃! g : G, g • x = y := by
  have he : Y.V.hom ((fst).left x) = Y.V.hom ((fst).left y) := by
    rw [productOpenProjection_eq Y O, productOpenProjection_eq Y O, hxy]
  obtain ⟨g, hg, hu⟩ := hY _ _ he
  refine ⟨g, productOpenPoint_ext Y O ((productDeckAction_fst Y O g x).trans hg), ?_⟩
  intro j hj
  apply hu j
  rw [← productDeckAction_fst Y O, hj]

/-- The product with an open is still a covering map of the open. -/
theorem productOpenProjection_isCoveringMap (hY : FibresSimplyTransitive Y)
    (hs : Function.Surjective Y.V.hom) : IsCoveringMap (pr).left :=
  (isQuotientCoveringMap_of_isLocalHomeomorph (isLocalHomeomorph_left pr)
    (productOpenProjection_surjective Y O hs) (productDeckAction_snd Y O)
    (productOpenProjection_fibresSimplyTransitive Y O hY)).isCoveringMap

variable (R : Type) [CommRing R] (M : Action (ModuleCat.{0} R) G)
  (hY : FibresSimplyTransitive Y) (hs : Function.Surjective Y.V.hom)
  (s : C(O, (Z).left)) (h : (pr).left ∘ s = id)

private instance : HasSheafify J (ModuleCat.{0} R) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology X) J (opensInclusion X)

set_option hygiene false in
local notation "sec" => ((constantAssociatedFunctor J Y).obj M).obj.obj (op W)

/-- A section of a topological torsor gives the actual associated sheaf sections
as locally constant coefficient functions on the open. -/
def topologicalAssociatedSectionsTrivialization :
    sec ≅ ModuleCat.of R (LocallyConstant O M.V) :=
  constantTopologicalAssociatedSectionsIso R Y M W ≪≫
    (equivariantLocallyConstantSectionsTrivialization (pr).left (productOpenProjection_isCoveringMap Y O hY hs)
      (productDeckAction_snd Y O) (productOpenProjection_fibresSimplyTransitive Y O hY) s h R M).toModuleIso

@[simp] theorem topologicalAssociatedSectionsTrivialization_hom_apply (t : sec) (x : O) :
    (topologicalAssociatedSectionsTrivialization Y O R M hY hs s h).hom t x =
      constantAssociatedSectionFunction R Y M W t (s x) := rfl

/-- On a connected open admitting a section, each lift of a point gives an evaluation
isomorphism for the actual associated sheaf. -/
def topologicalAssociatedSectionsEvaluationIso [PreconnectedSpace O] (x : (Z).left) : sec ≅ M.V :=
  haveI : PreconnectedSpace (W).left := inferInstanceAs (PreconnectedSpace O)
  constantTopologicalAssociatedSectionsIso R Y M W ≪≫
    (equivariantLocallyConstantSectionsEquivAt (pr).left (productOpenProjection_isCoveringMap Y O hY hs)
      (productDeckAction_snd Y O) (productOpenProjection_fibresSimplyTransitive Y O hY) s h R M x).toModuleIso

@[simp] theorem topologicalAssociatedSectionsEvaluationIso_hom_apply [PreconnectedSpace O]
    (t : sec) (x : (Z).left) :
    (topologicalAssociatedSectionsEvaluationIso Y O R M hY hs s h x).hom t =
      constantAssociatedSectionFunction R Y M W t x := by
  have : PreconnectedSpace (W).left := inferInstanceAs (PreconnectedSpace O)
  exact equivariantLocallyConstantSectionsEquivAt_apply (pr).left
    (productOpenProjection_isCoveringMap Y O hY hs) (productDeckAction_snd Y O)
    (productOpenProjection_fibresSimplyTransitive Y O hY) s h R M x
    ((constantTopologicalAssociatedSectionsIso R Y M W).hom t)

end Langlands.Shimura.Coefficients
