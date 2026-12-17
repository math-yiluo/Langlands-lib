import Langlands.Ngo.Hitchin.NeutralReduction
import Langlands.GroupScheme.ComponentConstantHom
import Langlands.GroupScheme.ComponentPointQuotient
import Langlands.GroupScheme.ConstantFiniteSections
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange

/-! # Marking components of a torsor on an exceptional fibre -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.RelativeIdentityComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.Neutral

/-- A finite étale quotient with a prescribed kernel on points of every test. -/
structure QuotientData {B : Scheme.{u}} (G : GroupScheme B) (U : Set G.X.left) where
  L : GroupScheme B
  fin : IsFinite L.X.hom
  et : Etale L.X.hom
  f : G ⟶ L
  onto : ∀ {W : Over B} (y : W ⟶ L.X), ∃ g : W ⟶ G.X, g ≫ f.hom.hom = y
  ker : ∀ {W : Over B} (g : W ⟶ G.X), g ≫ f.hom.hom = 1 ↔ Set.range g.left ⊆ U

section Field
open IdentityComponent ConstantFinite Langlands.AlgebraicGeometry.ComponentConstant

variable {k : Type u} [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (.of k)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "C" => ComponentPointQuotient G
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

private def onPoints : rationalPoints G →* rationalPoints (group (Spec (.of k)) C) where
  toFun x := point pt (componentPointProjection G x)
  map_one' := by rw [map_one, point_one]
  map_mul' x y := by rw [map_mul, point_mul]

omit [IsAlgClosed k] in
private lemma onPoints_constant (x y : rationalPoints G)
    (h : sectionComponent G.X x = sectionComponent G.X y) : onPoints G x = onPoints G y := by
  exact congrArg (point pt) ((componentPointEmbedding G).injective
    (show componentPointEmbedding G (componentPointProjection G x) =
      componentPointEmbedding G (componentPointProjection G y) from h))

def componentHom : G ⟶ group (Spec (.of k)) C :=
  GroupScheme.ComponentConstant.ofRationalGroupHom G _ (onPoints G) (onPoints_constant G)

lemma componentHom_point (x : rationalPoints G) :
    x ≫ (componentHom G).hom.hom = point pt (componentPointProjection G x) :=
  GroupScheme.ComponentConstant.comp_ofRationalGroupHom G _ (onPoints G) (onPoints_constant G) x

lemma label_componentHom (z : G.X.left) :
    componentPointEmbedding G (labels (componentHom G).hom.hom z) = ConnectedComponents.mk z := by
  obtain ⟨x, hx⟩ := sectionComponent_surjective G.X (ConnectedComponents.mk z)
  have h : x.left (basePoint k) ∈ connectedComponent z := ConnectedComponents.coe_eq_coe'.mp hx
  rw [(labels (componentHom G).hom.hom).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent h]
  have he : labels (componentHom G).hom.hom (x.left (basePoint k)) = componentPointProjection G x := by
    apply label_eq_of_mem
    change (x ≫ (componentHom G).hom.hom).left (basePoint k) ∈ _
    rw [componentHom_point]
    exact ⟨_, rfl⟩
  rw [he]
  exact hx

/-- Label the components by rational points modulo the identity component. -/
def componentQuotient : QuotientData G (identitySet G) where
  L := group (Spec (.of k)) C
  fin := inferInstance
  et := inferInstance
  f := componentHom G
  onto := by
    intro W y
    choose x hx using componentPointProjection_surjective G
    let a : C → (W ⟶ G.X) := fun c => toUnit W ≫ x c
    let d := labels y
    refine ⟨glue d a, hom_ext_of_const d ?_⟩
    intro V b c h
    rw [← Category.assoc, comp_glue_of_eq _ _ _ _ h]
    have he : b ≫ y = point V c := by
      simpa only [d, sectionOf_labels] using comp_sectionOf_of_eq d b c h
    dsimp only [a]
    rw [Category.assoc, Category.assoc, componentHom_point, hx, he]
    apply Over.OverMorphism.ext
    simp [point]
  ker := by
    intro W g
    have he : g ≫ (componentHom G).hom.hom = 1 ↔
        labels (g ≫ (componentHom G).hom.hom) = LocallyConstant.const W.left 1 := by
      rw [← sectionOf_injective.eq_iff, sectionOf_labels, sectionOf_const, point_one]
    rw [he, DFunLike.ext_iff, Set.range_subset_iff]
    apply forall_congr'
    intro z
    change labels (componentHom G).hom.hom (g.left z) = 1 ↔ _
    rw [← (componentPointEmbedding G).injective.eq_iff, label_componentHom,
      ← map_one (componentPointProjection G), componentPointEmbedding_projection]
    exact ConnectedComponents.coe_eq_coe'

end Field

section Quotients
variable {B S : Scheme.{u}} {G : GroupScheme B} {U : Set G.X.left}

/-- The all-test kernel and surjectivity are stable under pullback. -/
def QuotientData.pull (A : QuotientData G U) (a : S ⟶ B) :
    QuotientData ((baseChange a).obj G) ((pullback.fst G.X.hom a) ⁻¹' U) where
  L := (baseChange a).obj A.L
  fin := MorphismProperty.pullback_snd (P := @IsFinite) _ _ A.fin
  et := MorphismProperty.pullback_snd (P := @Etale) _ _ A.et
  f := (baseChange a).map A.f
  onto := by
    intro W y
    obtain ⟨x, hx⟩ := A.onto (baseChangePointsEquiv a A.L W y)
    refine ⟨(baseChangePointsEquiv a G W).symm x, ?_⟩
    apply (baseChangePointsEquiv a A.L W).injective
    rw [← hx]
    exact ((Over.mapPullbackAdj a).homEquiv_naturality_right_symm _ _).trans
      (congrArg (· ≫ A.f.hom.hom) ((baseChangePointsEquiv a G W).apply_symm_apply x))
  ker := by
    intro W g
    have h : baseChangePointsEquiv a A.L W (g ≫ ((baseChange a).map A.f).hom.hom) =
        baseChangePointsEquiv a G W g ≫ A.f.hom.hom :=
      (Over.mapPullbackAdj a).homEquiv_naturality_right_symm _ _
    rw [← (baseChangePointsEquiv a A.L W).injective.eq_iff, h, map_one, A.ker,
      Set.range_subset_iff, Set.range_subset_iff]
    rfl

def QuotientData.transport (A : QuotientData G U) {H : GroupScheme B} (e : H ≅ G) :
    QuotientData H (e.hom.hom.hom.left ⁻¹' U) where
  L := A.L
  fin := A.fin
  et := A.et
  f := e.hom ≫ A.f
  onto := by
    intro W y
    obtain ⟨x, hx⟩ := A.onto y
    refine ⟨x ≫ e.inv.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id_assoc, hx]
  ker := by
    intro W g
    change g ≫ e.hom.hom.hom ≫ A.f.hom.hom = 1 ↔ _
    rw [← Category.assoc, A.ker, Set.range_subset_iff, Set.range_subset_iff]
    rfl

end Quotients

section Marks
variable {B S : Scheme.{u}} {G : GroupScheme B} (Q : FppfTorsor G)

private theorem finiteEtale [IsFinite G.X.hom] [Etale G.X.hom] :
    IsFinite Q.X.hom ∧ Etale Q.X.hom := by
  have h : (ModObj.leftSMul G.X Q.X).left ≫ pullback.snd Q.X.hom Q.X.hom =
      pullback.snd G.X.hom Q.X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := Q.X))
  have : IsIso (ModObj.leftSMul G.X Q.X).left :=
    inferInstanceAs (IsIso ((Over.forget B).map (ModObj.leftSMul G.X Q.X)))
  have := Q.affine
  have hf : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) Q.X.hom :=
    ⟨⟨Q.surjective, Q.flat⟩, inferInstance⟩
  constructor
  · apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsFinite) hf
    rw [← IsIso.inv_hom_id_assoc (ModObj.leftSMul G.X Q.X).left
      (pullback.snd Q.X.hom Q.X.hom), h]
    infer_instance
  · apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale) hf
    rw [← IsIso.inv_hom_id_assoc (ModObj.leftSMul G.X Q.X).left
      (pullback.snd Q.X.hom Q.X.hom), h]
    infer_instance

/-- The labels on a fibre form a finite étale cover. Two points have the same
label exactly when their difference lies in the given open subgroup. -/
structure Mark (a : S ⟶ B) (U : Set G.X.left) where
  E : Over S
  fin : IsFinite E.hom
  et : Etale E.hom
  sur : Surjective E.hom
  lab : (Q.pullback a).X ⟶ E
  onto : ∀ {W : Over S} (_ : W ⟶ (Q.pullback a).X) (d : W ⟶ E),
    ∃ y : W ⟶ (Q.pullback a).X, y ≫ lab = d
  eq : ∀ {W : Over S} (x : W ⟶ (Q.pullback a).X) (g : W ⟶ ((baseChange a).obj G).X),
    (g • x) ≫ lab = x ≫ lab ↔ Set.range (g.left ≫ pullback.fst G.X.hom a) ⊆ U

theorem markExists [IsAffineHom G.X.hom] (a : S ⟶ B) (U : Set G.X.left)
    (A : QuotientData ((baseChange a).obj G) ((pullback.fst G.X.hom a) ⁻¹' U)) :
    Nonempty (Mark Q a U) := by
  have := A.fin
  have := A.et
  have : IsAffineHom ((baseChange a).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom G.X.hom›
  obtain ⟨R, ⟨f⟩⟩ := Along.exists_extension twistedTorsorStatement A.f (Q.pullback a)
  obtain ⟨hfin, het⟩ := finiteEtale R
  refine ⟨R.X, hfin, het, R.surjective, f.hom, ?_, ?_⟩
  · intro W x d
    obtain ⟨l, hl, -⟩ := R.simplyTransitive (x ≫ f.hom) d
    obtain ⟨g, rfl⟩ := A.onto l
    exact ⟨g • x, (f.equivariant g x).trans hl⟩
  · intro W x g
    rw [f.equivariant]
    have he : Set.range (g.left ≫ pullback.fst G.X.hom a) ⊆ U ↔
        Set.range g.left ⊆ (pullback.fst G.X.hom a) ⁻¹' U := by
      rw [Set.range_subset_iff, Set.range_subset_iff]
      rfl
    rw [he, ← A.ker]
    exact ⟨fun h => (R.simplyTransitive _ _).unique h (one_smul _ _), fun h => by rw [h, one_smul]⟩

end Marks

section Closed
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] {H G : GroupScheme X.left} {i : H ⟶ G}

lemma closedRange (hi : IsRelativeIdentityComponent G i) (v : X.left) (hv : IsClosed {v}) :
    pullback.fst G.X.hom (pointOfClosedPoint X.hom v hv) ⁻¹' Set.range i.hom.hom.left =
      IdentityComponent.identitySet ((baseChange (pointOfClosedPoint X.hom v hv)).obj G) := by
  let a := X.left.fromSpecResidueField v
  let b := Spec.map (residueFieldIsoBase X.hom v hv).hom
  have : IsIso b := by unfold b; infer_instance
  let j := (baseChange a).map i
  have : IsClosedImmersion j.hom.hom.left := hi.isClosedImmersion_residueFiber v
  have hc : ConnectedSpace (Set.range j.hom.hom.left) :=
    isConnected_iff_connectedSpace.mp (by
      dsimp only [j, a]
      rw [hi.range_residueFiber]
      exact isConnected_connectedComponent)
  have hc' : ConnectedSpace ((baseChange a).obj H).X.left :=
    j.hom.hom.left.isEmbedding.toHomeomorph.connectedSpace_iff.mpr hc
  have he : IsIso (pullback.fst (pullback.snd H.X.hom a) b) := by infer_instance
  have hc'' : ConnectedSpace ((baseChange (b ≫ a)).obj H).X.left :=
    (pullbackLeftPullbackSndIso H.X.hom a b).inv.homeomorph.connectedSpace_iff.mpr
      ((pullback.fst (pullback.snd H.X.hom a) b).homeomorph.connectedSpace_iff.mpr hc')
  have hp := overPullback_isPullback (b ≫ a) i.hom.hom
  let j' := (baseChange (b ≫ a)).map i
  have : IsOpenImmersion j'.hom.hom.left := MorphismProperty.of_isPullback hp.flip hi.isOpenImmersion
  have hr : Set.range j'.hom.hom.left = (pullback.fst G.X.hom (b ≫ a)) ⁻¹' Set.range i.hom.hom.left :=
    range_of_isPullback hp
  have : IsClosedImmersion j'.hom.hom.left := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [hr]
    let c := (pullbackLeftPullbackSndIso G.X.hom a b).inv ≫ pullback.fst (pullback.snd G.X.hom a) b
    have ee : c ≫ pullback.fst G.X.hom a = pullback.fst G.X.hom (b ≫ a) := by simp [c]
    rw [← ee]
    change IsClosed (c ⁻¹' ((G.X.hom.fiberι v) ⁻¹' Set.range i.hom.hom.left))
    rw [preimage_range_inclusion_eq_identitySet G i hi v]
    exact isClosed_connectedComponent.preimage c.continuous
  exact hr.symm.trans (IdentityComponent.range_eq_identitySet _ j')

end Closed

end Langlands.Ngo.Hitchin.Neutral
