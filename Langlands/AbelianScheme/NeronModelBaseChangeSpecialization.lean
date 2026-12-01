import Langlands.AbelianScheme.NeronInertiaTateHomNaturality
import Langlands.AbelianScheme.NeronModelHomExtension
import Langlands.AbelianScheme.GeometricSemiabelianReductionDescent
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.AbelianScheme.Tate.PrimeBaseChange
import Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaReduction
import Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement
import Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement
import Langlands.LinearAlgebra.AugmentationSubmoduleRank
import Langlands.GroupScheme.RelativeIdentityComponentMap
import Langlands.GroupScheme.SmoothFieldComponent

/-! # Specialization of Tate modules under base change of Néron models

Let `W → W₁` be a local homomorphism of strictly Henselian discrete valuation rings with
fraction fields `L ⊆ L'`, `L'/L` finite separable, and `N`, `N'` Néron models of an abelian
variety `A` over `L` and of `A_{L'}`. The Néron mapping property gives `F : N_{W₁} ⟶ N'`
extending the identity of `A_{L'}` (SGA 7 I, Exposé IX, 3.3). This module compares the
specialization isomorphisms `NeronModel.inertiaInvariantTateEquiv` of `N` and `N'` through `F`
and proves `NeronBaseChange.orthogonalityKernel_of_baseChange`: if `N'` has semiabelian
geometric special identity component and satisfies `NeronModel.OrthogonalityKernel`, then so
does `N`, assuming `TateInjectiveSemiabelianKernelStatement`. The packaged statement is
`NeronModelBaseChangeOrthogonalityKernelStatement`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.NeronBaseChange

open GroupScheme

variable {S S' S'' : Scheme.{u}}

@[reassoc]
lemma baseChangePointsEquiv_symm_left_fst (b : S' ⟶ S) (G : Grp (Over S)) (T : Over S')
    (y : (Over.map b).obj T ⟶ G.X) :
    ((baseChangePointsEquiv b G T).symm y).left ≫ pullback.fst G.X.hom b = y.left := by
  rw [← baseChangePointsEquiv_left, MulEquiv.apply_symm_apply]

@[reassoc]
lemma baseChangePointsEquiv_symm_left_snd (b : S' ⟶ S) (G : Grp (Over S)) (T : Over S')
    (y : (Over.map b).obj T ⟶ G.X) :
    ((baseChangePointsEquiv b G T).symm y).left ≫ pullback.snd G.X.hom b = T.hom :=
  Over.w ((baseChangePointsEquiv b G T).symm y)

@[reassoc]
lemma baseChangeCompIso_hom_fst_fst (b : S' ⟶ S) (c : S'' ⟶ S') (G : Grp (Over S)) :
    (Langlands.GroupScheme.baseChangeCompIso b c G).hom.hom.hom.left ≫
      pullback.fst (pullback.snd G.X.hom b) c ≫
      pullback.fst G.X.hom b = pullback.fst G.X.hom (c ≫ b) := by
  have h : (Langlands.GroupScheme.baseChangeCompIso b c G).hom.hom.hom.left ≫
      (Langlands.GroupScheme.baseChangeCompIso b c G).inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) (Langlands.GroupScheme.baseChangeCompIso b c G).hom_inv_id
  rw [← Langlands.GroupScheme.baseChangeCompIso_inv_fst, ← Category.assoc, h, Category.id_comp]

@[reassoc]
lemma commBaseChangeCompIso_hom_fst_fst (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).hom ≫
      pullback.fst (pullback.snd G.X.hom b) c ≫ pullback.fst G.X.hom b =
        pullback.fst G.X.hom (c ≫ b) :=
  baseChangeCompIso_hom_fst_fst b c G.toGrp

@[reassoc]
lemma commBaseChangeEqIso_hom_fst {b b' : S' ⟶ S} (h : b = b') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso h G).hom ≫
      pullback.fst G.X.hom b' = pullback.fst G.X.hom b := by
  subst h
  simp [GeometricSemiabelianDescent.commBaseChangeEqIso]

@[reassoc]
lemma commBaseChangeCompIso_inv_fst (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).inv ≫
      pullback.fst G.X.hom (c ≫ b) = pullback.fst (pullback.snd G.X.hom b) c ≫
        pullback.fst G.X.hom b :=
  Langlands.GroupScheme.baseChangeCompIso_inv_fst b c G.toGrp

@[reassoc]
lemma commBaseChangeCompIso_hom_snd (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).hom ≫
      pullback.snd (pullback.snd G.X.hom b) c = pullback.snd G.X.hom (c ≫ b) :=
  Over.w (CommGroupScheme.groupHom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).hom).hom.hom

@[reassoc]
lemma commBaseChangeCompIso_inv_snd (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).inv ≫
      pullback.snd G.X.hom (c ≫ b) = pullback.snd (pullback.snd G.X.hom b) c :=
  Over.w (CommGroupScheme.groupHom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).inv).hom.hom

@[reassoc]
lemma commBaseChangeEqIso_hom_snd {b b' : S' ⟶ S} (h : b = b') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso h G).hom ≫
      pullback.snd G.X.hom b' = pullback.snd G.X.hom b :=
  Over.w (CommGroupScheme.groupHom (GeometricSemiabelianDescent.commBaseChangeEqIso h G).hom).hom.hom

@[reassoc]
lemma commBaseChange_map_fst (b : S' ⟶ S) {G H : CommGroupScheme S} (f : G ⟶ H) :
    CommGroupScheme.hom ((CommGroupScheme.baseChange b).map f) ≫ pullback.fst H.X.hom b =
      pullback.fst G.X.hom b ≫ CommGroupScheme.hom f := by
  change ((Over.pullback b).map (CommGroupScheme.groupHom f).hom.hom).left ≫ _ = _
  simp [Over.pullback_map_left]

/-- Restriction of points along a morphism of base schemes: a section of `G` over `S` gives a
section of the pullback of `G` along `b : S' ⟶ S`. -/
def restrictPoints (b : S' ⟶ S) (G : Grp (Over S)) :
    (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk (𝟙 S') ⟶ ((Over.pullback b).mapGrp.obj G).X) :=
  (baseChangePointsEquiv b G (Over.mk (𝟙 S'))).symm.toMonoidHom.comp
    (precompPoints (Over.homMk b (by simp) : (Over.map b).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S))
      G)

@[reassoc]
lemma restrictPoints_left_fst (b : S' ⟶ S) (G : Grp (Over S)) (x : Over.mk (𝟙 S) ⟶ G.X) :
    (restrictPoints b G x).left ≫ pullback.fst G.X.hom b = b ≫ x.left :=
  baseChangePointsEquiv_symm_left_fst b G _ _

@[reassoc]
lemma restrictPoints_left_snd (b : S' ⟶ S) (G : Grp (Over S)) (x : Over.mk (𝟙 S) ⟶ G.X) :
    (restrictPoints b G x).left ≫ pullback.snd G.X.hom b = 𝟙 S' :=
  baseChangePointsEquiv_symm_left_snd b G _ _

/-- Restriction of points commutes with homomorphisms. -/
lemma restrictPoints_comp (b : S' ⟶ S) {G H : Grp (Over S)} (f : G ⟶ H)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    restrictPoints b H (x ≫ f.hom.hom) =
      restrictPoints b G x ≫ ((Over.pullback b).mapGrp.map f).hom.hom := by
  apply (baseChangePointsEquiv b H (Over.mk (𝟙 S'))).injective
  rw [baseChangePointsEquiv_comp]
  simp only [restrictPoints, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, precompPoints_apply, Category.assoc]

/-- Restriction of points along an isomorphism of base schemes is bijective. -/
lemma restrictPoints_bijective (b : S' ⟶ S) [IsIso b] (G : Grp (Over S)) :
    Function.Bijective (restrictPoints b G) := by
  let a : (Over.map b).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S) := Over.homMk b (by simp)
  have : IsIso a := by
    refine ⟨Over.homMk (inv b) (by simp), ?_, ?_⟩ <;> ext <;> simp [a]
  refine (baseChangePointsEquiv b G (Over.mk (𝟙 S'))).symm.bijective.comp ?_
  exact ⟨fun x y h => (cancel_epi a).mp h, fun y => ⟨inv a ≫ y, by simp [precompPoints_apply]⟩⟩


/-- Sections of `G` over `S` give sections of `H` over `S'` for a homomorphism `F` from the
pullback of `G` along `β : S' ⟶ S` to `H`: restriction along `β` followed by `F`. -/
def pointsMap (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) :
    (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk (𝟙 S') ⟶ H.X) :=
  (postcompPoints _ (CommGroupScheme.groupHom F)).comp (restrictPoints β G.toGrp)

lemma pointsMap_apply (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) (x : Over.mk (𝟙 S) ⟶ G.X) :
    pointsMap β F x = restrictPoints β G.toGrp x ≫ (CommGroupScheme.groupHom F).hom.hom :=
  rfl

@[simp]
lemma commBaseChange_obj_hom (b : S' ⟶ S) (G : CommGroupScheme S) :
    ((CommGroupScheme.baseChange b).obj G).X.hom = pullback.snd G.X.hom b := rfl

/-- A homomorphism of commutative group schemes commutes with the structure morphisms. -/
@[reassoc]
lemma hom_comp_structure {G H : CommGroupScheme S} (f : G ⟶ H) :
    CommGroupScheme.hom f ≫ H.X.hom = G.X.hom :=
  Over.w (CommGroupScheme.groupHom f).hom.hom

section Comparison

variable {T T' : Scheme.{u}}

/-- Restriction of sections along `b : S' ⟶ S`, with values in the base change of `G` as a
commutative group scheme. -/
def commRestrictPoints (b : S' ⟶ S) (G : CommGroupScheme S) :
    (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk (𝟙 S') ⟶ ((CommGroupScheme.baseChange b).obj G).X) :=
  restrictPoints b G.toGrp

@[reassoc]
lemma commRestrictPoints_left_fst (b : S' ⟶ S) (G : CommGroupScheme S)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    (commRestrictPoints b G x).left ≫ pullback.fst G.X.hom b = b ≫ x.left :=
  restrictPoints_left_fst b G.toGrp x

@[reassoc]
lemma commRestrictPoints_left_snd (b : S' ⟶ S) (G : CommGroupScheme S)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    (commRestrictPoints b G x).left ≫ pullback.snd G.X.hom b = 𝟙 S' :=
  restrictPoints_left_snd b G.toGrp x

lemma pointsMap_left (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) (x : Over.mk (𝟙 S) ⟶ G.X) :
    (pointsMap β F x).left = (commRestrictPoints β G x).left ≫ CommGroupScheme.hom F :=
  rfl

@[reassoc]
lemma commBaseChangeCompIso_hom_fst_fst' (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).hom ≫
      pullback.fst ((CommGroupScheme.baseChange b).obj G).X.hom c ≫ pullback.fst G.X.hom b =
        pullback.fst G.X.hom (c ≫ b) :=
  commBaseChangeCompIso_hom_fst_fst b c G

@[reassoc]
lemma commBaseChangeCompIso_hom_snd' (b : S' ⟶ S) (c : S'' ⟶ S') (G : CommGroupScheme S) :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso b c G).hom ≫
      pullback.snd ((CommGroupScheme.baseChange b).obj G).X.hom c =
        pullback.snd G.X.hom (c ≫ b) :=
  commBaseChangeCompIso_hom_snd b c G

/-- The comparison of special fibres. Let `F` be a homomorphism from the pullback of `G` along
`β : S' ⟶ S` to `H`, and let `g : T ⟶ S`, `g₁ : T' ⟶ S'` and `φ : T ⟶ T'` with
`g = (φ ≫ g₁) ≫ β`. The comparison is the homomorphism from the pullback of `G` along `g` to
the pullback along `φ` of the pullback of `H` along `g₁` induced by `F`. -/
def specialComparison (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) {g : T ⟶ S} {g₁ : T' ⟶ S'} (φ : T ⟶ T')
    (hg : g = (φ ≫ g₁) ≫ β) :
    (CommGroupScheme.baseChange g).obj G ⟶
      (CommGroupScheme.baseChange φ).obj ((CommGroupScheme.baseChange g₁).obj H) :=
  (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
    (GeometricSemiabelianDescent.commBaseChangeCompIso β (φ ≫ g₁) G).hom ≫
    (CommGroupScheme.baseChange (φ ≫ g₁)).map F ≫
    (GeometricSemiabelianDescent.commBaseChangeCompIso g₁ φ H).hom

lemma specialComparison_hom (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) {g : T ⟶ S} {g₁ : T' ⟶ S'} (φ : T ⟶ T')
    (hg : g = (φ ≫ g₁) ≫ β) :
    CommGroupScheme.hom (specialComparison β F φ hg) =
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
        CommGroupScheme.hom
          (GeometricSemiabelianDescent.commBaseChangeCompIso β (φ ≫ g₁) G).hom ≫
        CommGroupScheme.hom ((CommGroupScheme.baseChange (φ ≫ g₁)).map F) ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso g₁ φ H).hom :=
  rfl

/-- The restriction of a section along `g`, followed by the comparison, lies over the
restriction along `β` followed by `φ ≫ g₁`. -/
lemma commRestrictPoints_specialComparison_aux (β : S' ⟶ S) (G : CommGroupScheme S)
    {g : T ⟶ S} {g₁ : T' ⟶ S'} (φ : T ⟶ T') (hg : g = (φ ≫ g₁) ≫ β)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    (commRestrictPoints g G x).left ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
        CommGroupScheme.hom
          (GeometricSemiabelianDescent.commBaseChangeCompIso β (φ ≫ g₁) G).hom ≫
        pullback.fst ((CommGroupScheme.baseChange β).obj G).X.hom (φ ≫ g₁) =
      φ ≫ g₁ ≫ (commRestrictPoints β G x).left := by
  refine pullback.hom_ext (f := G.X.hom) (g := β) ?_ ?_
  · simp only [Category.assoc, commBaseChangeCompIso_hom_fst_fst' β (φ ≫ g₁) G,
      commBaseChangeEqIso_hom_fst hg G, commRestrictPoints_left_fst]
    rw [hg]
    simp only [Category.assoc]
  · have h : pullback.fst ((CommGroupScheme.baseChange β).obj G).X.hom (φ ≫ g₁) ≫
        pullback.snd G.X.hom β =
        pullback.snd ((CommGroupScheme.baseChange β).obj G).X.hom (φ ≫ g₁) ≫ φ ≫ g₁ :=
      pullback.condition
    simp only [Category.assoc, commRestrictPoints_left_snd, Category.comp_id]
    rw [h]
    simp only [commBaseChangeCompIso_hom_snd'_assoc β (φ ≫ g₁) G,
      commBaseChangeEqIso_hom_snd_assoc hg G, commRestrictPoints_left_snd_assoc]
    exact Category.id_comp _

/-- **The comparison on sections.** Restricting a section `x` of `G` along `g` and applying the
comparison gives the restriction along `φ` of the restriction along `g₁` of `pointsMap β F x`. -/
lemma commRestrictPoints_specialComparison (β : S' ⟶ S) {G : CommGroupScheme S}
    {H : CommGroupScheme S'} (F : (CommGroupScheme.baseChange β).obj G ⟶ H)
    {g : T ⟶ S} {g₁ : T' ⟶ S'} (φ : T ⟶ T') (hg : g = (φ ≫ g₁) ≫ β)
    (x : Over.mk (𝟙 S) ⟶ G.X) :
    commRestrictPoints g G x ≫ (CommGroupScheme.groupHom (specialComparison β F φ hg)).hom.hom =
      commRestrictPoints φ ((CommGroupScheme.baseChange g₁).obj H)
        (commRestrictPoints g₁ H (pointsMap β F x)) := by
  have hx := commRestrictPoints_specialComparison_aux β G φ hg x
  have e1 : (((commRestrictPoints g G x).left ≫ CommGroupScheme.hom (specialComparison β F φ hg)) ≫
      pullback.fst ((CommGroupScheme.baseChange g₁).obj H).X.hom φ) ≫ pullback.fst H.X.hom g₁ =
      φ ≫ g₁ ≫ (commRestrictPoints β G x).left ≫ CommGroupScheme.hom F := by
    rw [specialComparison_hom]
    simp only [Category.assoc, commBaseChangeCompIso_hom_fst_fst' g₁ φ H,
      commBaseChange_map_fst (φ ≫ g₁) F]
    rw [reassoc_of% hx]
  have e3 : ((commRestrictPoints g G x).left ≫ CommGroupScheme.hom (specialComparison β F φ hg)) ≫
      pullback.snd ((CommGroupScheme.baseChange g₁).obj H).X.hom φ = 𝟙 T := by
    have hc : CommGroupScheme.hom (specialComparison β F φ hg) ≫
        pullback.snd ((CommGroupScheme.baseChange g₁).obj H).X.hom φ = pullback.snd G.X.hom g :=
      hom_comp_structure _
    rw [Category.assoc, hc]
    exact commRestrictPoints_left_snd g G x
  have e2 : (((commRestrictPoints g G x).left ≫ CommGroupScheme.hom (specialComparison β F φ hg)) ≫
      pullback.fst ((CommGroupScheme.baseChange g₁).obj H).X.hom φ) ≫ pullback.snd H.X.hom g₁ =
      φ := by
    have hcond : pullback.fst ((CommGroupScheme.baseChange g₁).obj H).X.hom φ ≫
        pullback.snd H.X.hom g₁ =
        pullback.snd ((CommGroupScheme.baseChange g₁).obj H).X.hom φ ≫ φ :=
      pullback.condition
    rw [Category.assoc, hcond, ← Category.assoc, e3]
    exact Category.id_comp φ
  have f1 : ((commRestrictPoints φ ((CommGroupScheme.baseChange g₁).obj H)
      (commRestrictPoints g₁ H (pointsMap β F x))).left ≫
      pullback.fst ((CommGroupScheme.baseChange g₁).obj H).X.hom φ) ≫ pullback.fst H.X.hom g₁ =
      φ ≫ g₁ ≫ (commRestrictPoints β G x).left ≫ CommGroupScheme.hom F := by
    rw [commRestrictPoints_left_fst, Category.assoc, commRestrictPoints_left_fst, pointsMap_left]
  have f2 : ((commRestrictPoints φ ((CommGroupScheme.baseChange g₁).obj H)
      (commRestrictPoints g₁ H (pointsMap β F x))).left ≫
      pullback.fst ((CommGroupScheme.baseChange g₁).obj H).X.hom φ) ≫ pullback.snd H.X.hom g₁ =
      φ := by
    rw [commRestrictPoints_left_fst, Category.assoc, commRestrictPoints_left_snd,
      Category.comp_id]
  have f3 : (commRestrictPoints φ ((CommGroupScheme.baseChange g₁).obj H)
      (commRestrictPoints g₁ H (pointsMap β F x))).left ≫
      pullback.snd ((CommGroupScheme.baseChange g₁).obj H).X.hom φ = 𝟙 T :=
    commRestrictPoints_left_snd _ _ _
  apply Over.OverMorphism.ext
  show (commRestrictPoints g G x).left ≫ CommGroupScheme.hom (specialComparison β F φ hg) = _
  refine pullback.hom_ext (f := ((CommGroupScheme.baseChange g₁).obj H).X.hom) (g := φ) ?_ ?_
  · refine pullback.hom_ext (f := H.X.hom) (g := g₁) ?_ ?_
    · exact e1.trans f1.symm
    · exact e2.trans f2.symm
  · exact e3.trans f3.symm

end Comparison

section PointMaps

open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp)

/-- Restriction of points along an isomorphism of base schemes, with values in the base change
as a commutative group scheme, is bijective. -/
lemma commRestrictPoints_bijective (b : S' ⟶ S) [IsIso b] (G : CommGroupScheme S) :
    Function.Bijective (commRestrictPoints b G) :=
  restrictPoints_bijective b G.toGrp

/-- Postcomposition with the base change of a homomorphism commutes with restriction of
points. -/
lemma postcompPoints_baseChange_comp_commRestrictPoints (b : S' ⟶ S) {G H : CommGroupScheme S}
    (f : G ⟶ H) :
    (postcompPoints (Over.mk (𝟙 S'))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f))).comp
        (commRestrictPoints b G) =
      (commRestrictPoints b H).comp
        (postcompPoints (Over.mk (𝟙 S)) (CommGroupScheme.groupHom f)) := by
  apply MonoidHom.ext
  intro x
  exact (restrictPoints_comp b (CommGroupScheme.groupHom f) x).symm

/-- Postcomposition with a composite is the composite of the postcompositions. -/
lemma postcompPoints_comp_comp {G H K : CommGroupScheme S} (f : G ⟶ H) (g : H ⟶ K)
    (T : Over S) :
    (postcompPoints T (CommGroupScheme.groupHom g)).comp
        (postcompPoints T (CommGroupScheme.groupHom f)) =
      postcompPoints T (CommGroupScheme.groupHom (f ≫ g)) := by
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, postcompPoints_apply]
  rw [Category.assoc]
  rfl

/-- Over an isomorphism of base schemes, postcomposition with the base change of `f` is
injective on points when postcomposition with `f` is. -/
lemma postcompPoints_baseChange_injective (b : S' ⟶ S) [IsIso b] {G H : CommGroupScheme S}
    (f : G ⟶ H)
    (hf : Function.Injective (postcompPoints (Over.mk (𝟙 S)) (CommGroupScheme.groupHom f))) :
    Function.Injective (postcompPoints (Over.mk (𝟙 S'))
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f))) := by
  intro x y h
  obtain ⟨x₀, rfl⟩ := (commRestrictPoints_bijective b G).2 x
  obtain ⟨y₀, rfl⟩ := (commRestrictPoints_bijective b G).2 y
  have hx := DFunLike.congr_fun (postcompPoints_baseChange_comp_commRestrictPoints b f) x₀
  have hy := DFunLike.congr_fun (postcompPoints_baseChange_comp_commRestrictPoints b f) y₀
  simp only [MonoidHom.comp_apply] at hx hy
  rw [hx, hy] at h
  exact congrArg _ (hf ((commRestrictPoints_bijective b H).1 h))

/-- The rational Tate form of `postcompPoints_baseChange_comp_commRestrictPoints`. -/
lemma rationalPointMap_postcompPoints_baseChange (b : S' ⟶ S) {G H : CommGroupScheme S}
    (f : G ⟶ H) (p : ℕ) [Fact p.Prime]
    (w : GroupScheme.Tate.PrimeAdic.Rational G.toGrp (Over.mk (𝟙 S)) p) :
    rationalPointMap p (postcompPoints (Over.mk (𝟙 S'))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f)))
        (rationalPointMap p (commRestrictPoints b G) w) =
      rationalPointMap p (commRestrictPoints b H)
        (rationalPointMap p (postcompPoints (Over.mk (𝟙 S)) (CommGroupScheme.groupHom f)) w) := by
  calc _ = rationalPointMap p ((postcompPoints (Over.mk (𝟙 S'))
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f))).comp
          (commRestrictPoints b G)) w := by
        rw [rationalPointMap_comp, LinearMap.comp_apply]
    _ = rationalPointMap p ((commRestrictPoints b H).comp
          (postcompPoints (Over.mk (𝟙 S)) (CommGroupScheme.groupHom f))) w := by
        rw [postcompPoints_baseChange_comp_commRestrictPoints]
    _ = _ := by rw [rationalPointMap_comp, LinearMap.comp_apply]

end PointMaps

section Generic

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {W₁ L' : Type u} [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
  [Field L'] [Algebra W₁ L'] [IsFractionRing W₁ L'] [Algebra L L'] [Algebra W W₁]
  [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L']

omit [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W L] [IsDomain W₁]
  [IsDiscreteValuationRing W₁] [IsFractionRing W₁ L'] in
variable (W L W₁ L') in
/-- The square of generic points of `Spec W₁ ⟶ Spec W` and `Spec L' ⟶ Spec L`. -/
lemma genericSquare :
    NeronModelInfra.specGenericFibreInclusion W₁ L' ≫ Spec.algebraMap W W₁ =
      Spec.algebraMap L L' ≫ NeronModelInfra.specGenericFibreInclusion W L := by
  simp only [NeronModelInfra.specGenericFibreInclusion_eq, Spec.algebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
  (N' : NeronModel W₁ L' ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A))

/-- The generic fibre of the base change of `N` to `W₁` is identified with the generic fibre
of `N'`: both are the base change of `A` to `L'`. -/
def genericBaseChangeIso :
    (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).obj
        ((CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group) ≅
      (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).obj
        N'.group :=
  (GeometricSemiabelianDescent.commBaseChangeCompIso _ _ N.group).symm ≪≫
    GeometricSemiabelianDescent.commBaseChangeEqIso (genericSquare W L W₁ L') N.group ≪≫
    GeometricSemiabelianDescent.commBaseChangeCompIso _ _ N.group ≪≫
    (CommGroupScheme.baseChange (Spec.algebraMap L L')).mapIso N.genericIso.symm ≪≫
    N'.genericIso

/-- The Néron mapping property of `N'` extends the generic identification to a homomorphism
from the base change of `N` to `N'`. -/
theorem exists_baseChangeHom :
    ∃ F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group,
      (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom := by
  have : Smooth N.group.X.hom := N.property.smooth
  have : Smooth ((CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group).X.hom := by
    change Smooth (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
    infer_instance
  obtain ⟨F, hF⟩ := baseChange_map_surjective_of_neronModelPropertyBundle L'
    ((CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group).toGrp N'.group.toGrp
    N'.property (CommGroupScheme.groupHom (genericBaseChangeIso N N').hom)
  exact ⟨Additive.ofMul F, congrArg Additive.ofMul hF⟩

variable (W₁ L') in
/-- The comparison of the generic fibre of the base change of `N` with the generic fibre of
`N`, over `Spec L' ⟶ Spec L`. -/
def genericComparison :
    pullback (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
        (NeronModelInfra.specGenericFibreInclusion W₁ L') ⟶
      pullback N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ Spec.algebraMap L L')
    (by
      rw [Category.assoc, pullback.condition (f := N.group.X.hom), ← Category.assoc,
        pullback.condition (f := pullback.snd N.group.X.hom (Spec.algebraMap W W₁)),
        Category.assoc, genericSquare W L W₁ L', Category.assoc])

omit [IsDomain W₁] [IsDiscreteValuationRing W₁] [IsFractionRing W₁ L'] in
@[reassoc (attr := simp)]
lemma genericComparison_fst :
    genericComparison W₁ L' N ≫
        pullback.fst N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) =
      pullback.fst (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
          (NeronModelInfra.specGenericFibreInclusion W₁ L') ≫
        pullback.fst N.group.X.hom (Spec.algebraMap W W₁) :=
  pullback.lift_fst _ _ _

omit [IsDomain W₁] [IsDiscreteValuationRing W₁] [IsFractionRing W₁ L'] in
@[reassoc (attr := simp)]
lemma genericComparison_snd :
    genericComparison W₁ L' N ≫
        pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) =
      pullback.snd (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
          (NeronModelInfra.specGenericFibreInclusion W₁ L') ≫ Spec.algebraMap L L' :=
  pullback.lift_snd _ _ _

omit [IsDomain W₁] [IsDiscreteValuationRing W₁] [IsFractionRing W₁ L'] in
/-- The composite of the canonical identifications of the generic fibre of the base change of
`N` with the base change of the generic fibre of `N`, followed by the projection, is the
generic comparison. -/
lemma baseChangeIsoChain_fst :
    CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
        (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso
        (genericSquare W L W₁ L') N.group).hom ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
        (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
      pullback.fst (pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L))
        (Spec.algebraMap L L') =
    genericComparison W₁ L' N := by
  apply pullback.hom_ext
  · simp only [genericComparison_fst, Category.assoc,
      commBaseChangeCompIso_hom_fst_fst (NeronModelInfra.specGenericFibreInclusion W L)
        (Spec.algebraMap L L') N.group,
      commBaseChangeEqIso_hom_fst (genericSquare W L W₁ L') N.group,
      commBaseChangeCompIso_inv_fst (Spec.algebraMap W W₁)
        (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group]
  · simp only [genericComparison_snd, Category.assoc]
    rw [pullback.condition (f := pullback.snd N.group.X.hom
      (NeronModelInfra.specGenericFibreInclusion W L))]
    simp only [commBaseChangeCompIso_hom_snd_assoc (NeronModelInfra.specGenericFibreInclusion W L)
        (Spec.algebraMap L L') N.group,
      commBaseChangeEqIso_hom_snd_assoc (genericSquare W L W₁ L') N.group,
      commBaseChangeCompIso_inv_snd_assoc (Spec.algebraMap W W₁)
        (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group]

variable {N N'}

/-- The generic fibre of `F`, followed by the inverse generic identification of `N'`, is the
chain of canonical identifications followed by the base change of the inverse generic
identification of `N`. -/
lemma map_comp_genericIso_inv
    {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom) :
    (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F ≫
      N'.genericIso.inv =
      (GeometricSemiabelianDescent.commBaseChangeCompIso
        (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
      (GeometricSemiabelianDescent.commBaseChangeEqIso (genericSquare W L W₁ L') N.group).hom ≫
      (GeometricSemiabelianDescent.commBaseChangeCompIso
        (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
      (CommGroupScheme.baseChange (Spec.algebraMap L L')).map N.genericIso.inv := by
  rw [hF, genericBaseChangeIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

omit [Algebra W L'] [IsScalarTower W L L'] in
lemma baseChange_map_genericIso_inv_fst :
    CommGroupScheme.hom
        ((CommGroupScheme.baseChange (Spec.algebraMap L L')).map N.genericIso.inv) ≫
        pullback.fst A.X.hom (Spec.algebraMap L L') =
      pullback.fst (pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L))
        (Spec.algebraMap L L') ≫ CommGroupScheme.hom N.genericIso.inv :=
  commBaseChange_map_fst _ _

lemma map_comp_genericIso_inv_fst
    {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom) :
    CommGroupScheme.hom
        ((CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F) ≫
        CommGroupScheme.hom N'.genericIso.inv ≫ pullback.fst A.X.hom (Spec.algebraMap L L') =
      CommGroupScheme.hom ((GeometricSemiabelianDescent.commBaseChangeCompIso
          (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
        (GeometricSemiabelianDescent.commBaseChangeEqIso
          (genericSquare W L W₁ L') N.group).hom ≫
        (GeometricSemiabelianDescent.commBaseChangeCompIso
          (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
        (CommGroupScheme.baseChange (Spec.algebraMap L L')).map N.genericIso.inv) ≫
        pullback.fst A.X.hom (Spec.algebraMap L L') := by
  rw [← Category.assoc, ← CommGroupScheme.hom_comp, map_comp_genericIso_inv hF]
  rfl

/-- The defining property of the homomorphism `F` from the base change of `N` to `N'`, in terms
of generic fibres. -/
lemma hom_map_genericIso_inv_fst
    {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom) :
    CommGroupScheme.hom
        ((CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F) ≫
      CommGroupScheme.hom N'.genericIso.inv ≫ pullback.fst A.X.hom (Spec.algebraMap L L') =
    genericComparison W₁ L' N ≫ CommGroupScheme.hom N.genericIso.inv := by
  have h2 := baseChange_map_genericIso_inv_fst (L' := L') (N := N)
  have h3 := baseChangeIsoChain_fst (W₁ := W₁) (L' := L') N
  calc _ = CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso
          (genericSquare W L W₁ L') N.group).hom ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
        CommGroupScheme.hom
          ((CommGroupScheme.baseChange (Spec.algebraMap L L')).map N.genericIso.inv) ≫
        pullback.fst A.X.hom (Spec.algebraMap L L') := by
        rw [map_comp_genericIso_inv_fst hF, CommGroupScheme.hom_comp, CommGroupScheme.hom_comp,
          CommGroupScheme.hom_comp]
        simp only [Category.assoc]
    _ = CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso
          (genericSquare W L W₁ L') N.group).hom ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
        (pullback.fst (pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L))
          (Spec.algebraMap L L') ≫ CommGroupScheme.hom N.genericIso.inv) :=
        congrArg (fun k => CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
          CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso
            (genericSquare W L W₁ L') N.group).hom ≫
          CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
            (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
          k) h2
    _ = (CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (Spec.algebraMap W W₁) (NeronModelInfra.specGenericFibreInclusion W₁ L') N.group).inv ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso
          (genericSquare W L W₁ L') N.group).hom ≫
        CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso
          (NeronModelInfra.specGenericFibreInclusion W L) (Spec.algebraMap L L') N.group).hom ≫
        pullback.fst (pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L))
          (Spec.algebraMap L L')) ≫ CommGroupScheme.hom N.genericIso.inv := by
        simp only [Category.assoc]
    _ = _ := congrArg (· ≫ CommGroupScheme.hom N.genericIso.inv) h3


lemma genericPointsHom_left {W₂ L₂ : Type u} [CommRing W₂] [IsDomain W₂]
    [IsDiscreteValuationRing W₂] [Field L₂] [Algebra W₂ L₂] [IsFractionRing W₂ L₂]
    {A₂ : AbelianScheme (Spec (CommRingCat.of L₂))} (N₂ : NeronModel W₂ L₂ A₂)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of W₂))) ⟶ N₂.group.X) :
    (N₂.genericPointsHom x).left =
      ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W₂ L₂) N₂.group.toGrp
          (Over.mk (𝟙 _))).symm (NeronModel.genericBase (W := W₂) (L := L₂) ≫ x)).left ≫
        CommGroupScheme.hom N₂.genericIso.inv :=
  rfl

lemma baseChangePointsEquiv_symm_comp (b : S' ⟶ S) {G H : Grp (Over S)} (f : G ⟶ H)
    (T : Over S') (z : (Over.map b).obj T ⟶ G.X) :
    (baseChangePointsEquiv b H T).symm (z ≫ f.hom.hom) =
      (baseChangePointsEquiv b G T).symm z ≫ ((Over.pullback b).mapGrp.map f).hom.hom := by
  apply (baseChangePointsEquiv b H T).injective
  rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

omit [IsDomain W₁] [IsDiscreteValuationRing W₁] [IsFractionRing W₁ L'] in
/-- Restricting a point of `N` to `Spec L'` through `Spec W₁` and through `Spec L` gives the
same point of the generic fibre of `N`. -/
lemma restrictPoints_genericComparison (x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) :
    ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W₁ L')
        ((Over.pullback (Spec.algebraMap W W₁)).mapGrp.obj N.group.toGrp) (Over.mk (𝟙 _))).symm
        (NeronModel.genericBase (W := W₁) (L := L') ≫
          restrictPoints (Spec.algebraMap W W₁) N.group.toGrp x)).left ≫
      genericComparison W₁ L' N =
    Spec.algebraMap L L' ≫
      ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W L) N.group.toGrp
        (Over.mk (𝟙 _))).symm (NeronModel.genericBase (W := W) (L := L) ≫ x)).left := by
  have h₁ : ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W₁ L')
      ((Over.pullback (Spec.algebraMap W W₁)).mapGrp.obj N.group.toGrp) (Over.mk (𝟙 _))).symm
      (NeronModel.genericBase (W := W₁) (L := L') ≫
        restrictPoints (Spec.algebraMap W W₁) N.group.toGrp x)).left ≫
      pullback.fst (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
        (NeronModelInfra.specGenericFibreInclusion W₁ L') =
      (NeronModel.genericBase (W := W₁) (L := L') ≫
        restrictPoints (Spec.algebraMap W W₁) N.group.toGrp x).left :=
    baseChangePointsEquiv_symm_left_fst _ _ _ _
  have h₂ : ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W₁ L')
      ((Over.pullback (Spec.algebraMap W W₁)).mapGrp.obj N.group.toGrp) (Over.mk (𝟙 _))).symm
      (NeronModel.genericBase (W := W₁) (L := L') ≫
        restrictPoints (Spec.algebraMap W W₁) N.group.toGrp x)).left ≫
      pullback.snd (pullback.snd N.group.X.hom (Spec.algebraMap W W₁))
        (NeronModelInfra.specGenericFibreInclusion W₁ L') = 𝟙 _ :=
    baseChangePointsEquiv_symm_left_snd _ _ _ _
  have h₃ := baseChangePointsEquiv_symm_left_fst (NeronModelInfra.specGenericFibreInclusion W L)
    N.group.toGrp (Over.mk (𝟙 _)) (NeronModel.genericBase (W := W) (L := L) ≫ x)
  have h₄ : ((baseChangePointsEquiv (NeronModelInfra.specGenericFibreInclusion W L)
      N.group.toGrp (Over.mk (𝟙 _))).symm (NeronModel.genericBase (W := W) (L := L) ≫ x)).left ≫
      pullback.snd N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) = 𝟙 _ :=
    baseChangePointsEquiv_symm_left_snd _ _ _ _
  apply pullback.hom_ext
  · simp only [Category.assoc, genericComparison_fst, reassoc_of% h₁, h₃, Over.comp_left,
      restrictPoints_left_fst]
    simp only [NeronModel.genericBase, Over.homMk_left]
    rw [← Category.assoc, genericSquare W L W₁ L', Category.assoc]
  · simp only [Category.assoc, genericComparison_snd, reassoc_of% h₂, h₄]
    exact (Category.comp_id _).symm

/-- **Generic comparison on points.** For a geometric point `t` of `Spec L'` and an integral
point `x` of `N`, the point `N'.geometricPointsHom t (pointsMap F x)` of `A_{L'}`, read as a
point of `A` through `baseChangePointsEquiv`, is the point `N.geometricPointsHom` of `x` at
`t ≫ (Spec L' ⟶ Spec L)`. -/
theorem geometricPointsHom_pointsMap
    {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L'))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) :
    baseChangePointsEquiv (Spec.algebraMap L L') A.toGrp (Over.mk t)
        (N'.geometricPointsHom t (pointsMap (Spec.algebraMap W W₁) F x)) =
      N.geometricPointsHom (t ≫ Spec.algebraMap L L') x := by
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left]
  change (t ≫ (N'.genericPointsHom (pointsMap (Spec.algebraMap W W₁) F x)).left) ≫ _ =
    (t ≫ Spec.algebraMap L L') ≫ (N.genericPointsHom x).left
  rw [genericPointsHom_left, genericPointsHom_left]
  have h1 : NeronModel.genericBase (W := W₁) (L := L') ≫ pointsMap (Spec.algebraMap W W₁) F x =
      (NeronModel.genericBase (W := W₁) (L := L') ≫
        restrictPoints (Spec.algebraMap W W₁) N.group.toGrp x) ≫
        (CommGroupScheme.groupHom F).hom.hom := by
    simp only [pointsMap, MonoidHom.coe_comp, Function.comp_apply, postcompPoints_apply,
      Category.assoc]
    rfl
  rw [h1, baseChangePointsEquiv_symm_comp]
  change (t ≫ _ ≫ CommGroupScheme.hom
      ((CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F) ≫
      CommGroupScheme.hom N'.genericIso.inv) ≫ _ = _
  simp only [Category.assoc]
  rw [hom_map_genericIso_inv_fst hF, ← Category.assoc _ (genericComparison W₁ L' N),
    restrictPoints_genericComparison]
  simp only [Category.assoc]

end Generic

section TateBaseChange

/-- The rational Tate base change map is the rational Tate map of the base change of points. -/
lemma rationalBaseChange_eq_rationalPointMap (b : S' ⟶ S) (G : Grp (Over S))
    [IsCommMonObj G.X] (T : Over S') (p : ℕ) [Fact p.Prime] :
    (Langlands.GroupScheme.Tate.PrimeAdic.rationalBaseChange b G T p).toLinearMap =
      Langlands.GroupScheme.Tate.PrimeAdic.rationalPointMap p
        (baseChangePointsEquiv b G T).toMonoidHom := by
  have h : (Langlands.GroupScheme.Tate.PrimeAdic.integralBaseChange b G T p).toLinearMap =
      Langlands.GroupScheme.Tate.PrimeAdic.pointMap p
        (baseChangePointsEquiv b G T).toMonoidHom := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    apply GroupScheme.Tate.toSection_injective
    rfl
  change (Langlands.GroupScheme.Tate.PrimeAdic.integralBaseChange b G T p).toLinearMap.baseChange
    ℚ_[p] = _
  rw [h]
  rfl

end TateBaseChange

section GenericTate

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {W₁ L' : Type u} [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
  [Field L'] [Algebra W₁ L'] [IsFractionRing W₁ L'] [Algebra L L'] [Algebra W W₁]
  [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L']
  {A : AbelianScheme (Spec (CommRingCat.of L))} {N : NeronModel W L A}
  {N' : NeronModel W₁ L' ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A)}

/-- **Generic comparison on Tate modules.** The rational Tate base change comparison of
`Spec L' ⟶ Spec L` at `t` sends the image of `w` through `pointsMap F` and `N'` to the image
of `w` through `N` at `t ≫ (Spec L' ⟶ Spec L)`. -/
theorem rationalBaseChange_geometricPointsHom_pointsMap
    {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L'))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ) :
    Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ
        (GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (N'.geometricPointsHom t)
          (GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (pointsMap (Spec.algebraMap W W₁) F)
            w)) =
      GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ
        (N.geometricPointsHom (t ≫ Spec.algebraMap L L')) w := by
  have h := rationalBaseChange_eq_rationalPointMap (Spec.algebraMap L L') A.toGrp (Over.mk t) ℓ
  have hc : (baseChangePointsEquiv (Spec.algebraMap L L') A.toGrp (Over.mk t)).toMonoidHom.comp
      ((N'.geometricPointsHom t).comp (pointsMap (Spec.algebraMap W W₁) F)) =
      N.geometricPointsHom (t ≫ Spec.algebraMap L L') :=
    MonoidHom.ext (geometricPointsHom_pointsMap hF t)
  calc _ = (GroupScheme.Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A.toGrp
          (Over.mk t) ℓ).toLinearMap
        (GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (N'.geometricPointsHom t)
          (GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (pointsMap (Spec.algebraMap W W₁) F)
            w)) := rfl
    _ = GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ
          ((baseChangePointsEquiv (Spec.algebraMap L L') A.toGrp (Over.mk t)).toMonoidHom.comp
            ((N'.geometricPointsHom t).comp (pointsMap (Spec.algebraMap W W₁) F))) w := by
        rw [h, GroupScheme.Tate.PrimeAdic.rationalPointMap_comp,
          GroupScheme.Tate.PrimeAdic.rationalPointMap_comp]
        rfl
    _ = _ := by rw [hc]; rfl

/-- The rational Tate map of `geometricPointsHom` lands in the subspace fixed by the
fundamental group. -/
theorem rationalPointMap_geometricPointsHom_mem_rationalFixed {W₂ L₂ : Type u} [CommRing W₂]
    [IsDomain W₂] [IsDiscreteValuationRing W₂] [Field L₂] [Algebra W₂ L₂] [IsFractionRing W₂ L₂]
    {A₂ : AbelianScheme (Spec (CommRingCat.of L₂))} (N₂ : NeronModel W₂ L₂ A₂)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L₂))
    (ℓ : ℕ) [Fact ℓ.Prime] (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L₂), ⊤)))
    (w : GroupScheme.Tate.PrimeAdic.Rational N₂.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W₂)))) ℓ) :
    GroupScheme.Tate.PrimeAdic.rationalPointMap ℓ (N₂.geometricPointsHom t) w ∈
      Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale A₂ ℓ hu := by
  rw [← Tate.PrimeAdic.range_rationalPointMap_eq_rationalFixed (N₂.geometricPointsHom_injective t)
    (N₂.levelMonodromy_fixed_iff_exists t ℓ hu)]
  exact LinearMap.mem_range_self _ w

end GenericTate

section GroupPart

variable {L L' : Type u} [Field L] [Field L'] [Algebra L L'] [Module.Finite L L']
  [Algebra.IsSeparable L L'] (A : AbelianScheme (Spec (CommRingCat.of L)))
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))

/-- **Augmentation vectors under a finite separable extension.** Let `y` be a vector of the
rational Tate module of `A_{L'}` at `t` whose image under the base change comparison is fixed
by the fundamental group of `Spec L` at `t ≫ (Spec L' ⟶ Spec L)` and lies in its augmentation
subspace. Then `y` lies in the augmentation subspace for the fundamental group of `Spec L'` at
`t`. The proof averages over the normal core of the stabilizer of the point `t` of the cover
`Spec L'`, whose elements come from the fundamental group of `Spec L'`. -/
theorem mem_augmentation_of_rationalBaseChange
    (y : Tate.PrimeAdic.Rational ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A)
      (Over.mk t) ℓ)
    (hfix : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ y ∈
      Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
        torsionFiniteEtale A ℓ hu)
    (haug : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ y ∈
      ⨆ g : FundamentalGroup (t ≫ Spec.algebraMap L L') (geometricFiberFinite _),
        LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation
          (t ≫ Spec.algebraMap L L') (geometricFiberFinite _) torsionFiniteEtale A ℓ hu
            g).toLinearMap - 1)) :
    y ∈ ⨆ σ : FundamentalGroup t (geometricFiberFinite t),
      LinearMap.range ((Tate.PrimeAdic.rationalMonodromyRepresentation t (geometricFiberFinite t)
        torsionFiniteEtale ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu'
          σ).toLinearMap - 1) := by
  let hs := geometricFiberFinite (t ≫ Spec.algebraMap L L')
  let ht := geometricFiberFinite t
  let Z := fieldExtensionCover L L'
  let x : Fiber (t ≫ Spec.algebraMap L L') Z := Over.homMk t rfl
  let H := MulAction.stabilizer (FundamentalGroup (t ≫ Spec.algebraMap L L') hs) x
  have : Finite (Fiber (t ≫ Spec.algebraMap L L') Z) := hs Z
  have : Finite (FundamentalGroup (t ≫ Spec.algebraMap L L') hs ⧸ H) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer _ x)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let ρ := Tate.PrimeAdic.rationalMonodromyRepresentation (t ≫ Spec.algebraMap L L') hs
    torsionFiniteEtale A ℓ hu
  let ρ' := Tate.PrimeAdic.rationalMonodromyRepresentation t ht
    torsionFiniteEtale ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu'
  let e := Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ
  have hmem := Langlands.LinearAlgebra.fixed_inf_augmentation_le_augmentation_of_normal ρ
    H.normalCore (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero) ⟨hfix, haug⟩
  have key : ∀ h : H.normalCore, LinearMap.range ((ρ h).toLinearMap - 1) ≤
      (⨆ σ : FundamentalGroup t ht, LinearMap.range ((ρ' σ).toLinearMap - 1)).map
        e.toLinearMap := by
    intro h
    rintro _ ⟨z, rfl⟩
    obtain ⟨σ, hσ⟩ := (exists_fundamentalGroupMap_eq_iff (t ≫ Spec.algebraMap L L') hs Z x ht
      h).mpr (MulAction.mem_stabilizer_iff.mp (H.normalCore_le h.2))
    obtain ⟨z', rfl⟩ := e.surjective z
    refine ⟨((ρ' σ).toLinearMap - 1) z', Submodule.mem_iSup_of_mem σ ⟨z', rfl⟩, ?_⟩
    have hm := Tate.PrimeAdic.rationalBaseChange_monodromy (Spec.algebraMap L L') t ht hs
      torsionFiniteEtale A ℓ hu hu' σ z'
    have hm' : e (ρ' σ z') = ρ h (e z') := by
      rw [← hσ]
      exact hm
    show e.toLinearMap (((ρ' σ).toLinearMap - 1) z') = ((ρ h).toLinearMap - 1) (e.toLinearMap z')
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
      map_sub]
    exact congrArg (fun a => a - e z') hm'
  obtain ⟨y', hy', hyy'⟩ := Submodule.mem_map.mp ((iSup_le key) hmem)
  have : y' = y := e.injective hyy'
  exact this ▸ hy'

end GroupPart

section SpecialFibre

/-- A relative identity component of the geometric special fibre of a Néron model is
geometrically connected. -/
theorem identityComponent_geometricallyConnected {W L : Type u} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] [Algebra W L] [IsFractionRing W L]
    {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    GeometricallyConnected J.X.hom := by
  have : Smooth N.group.X.hom := N.property.smooth
  have hsm : Smooth N.geometricSpecialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  obtain ⟨H, j, hj, -, hconn⟩ := GroupScheme.RelativeIdentityComponent.smoothExistence _
    N.geometricSpecialFibre.toGrp hsm
  have : GeometricallyConnected H.X.hom := hconn
  exact hi.geometricallyConnected hj

/-- A relative identity component of the geometric special fibre of a Néron model is smooth,
quasi-compact and connected. -/
theorem identityComponent_smooth_quasiCompact_connected {W L : Type u} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] [Algebra W L] [IsFractionRing W L]
    {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    Smooth J.X.hom ∧ QuasiCompact J.X.hom ∧ ConnectedSpace J.X.left := by
  have : Smooth N.group.X.hom := N.property.smooth
  have hsm : Smooth N.geometricSpecialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : IsOpenImmersion (CommGroupScheme.hom i) := hi.isOpenImmersion
  have hJ : Smooth J.X.hom := by
    rw [← hom_comp_structure i]
    infer_instance
  have : GeometricallyConnected J.X.hom := identityComponent_geometricallyConnected N i hi
  have hc : ConnectedSpace J.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := J.X.hom)
  have : Smooth J.toGrp.X.hom := hJ
  have : ConnectedSpace J.toGrp.X.left := hc
  exact ⟨hJ, GroupScheme.quasiCompact_of_smooth_connected J.toGrp, hc⟩

/-- A prime invertible in a local ring `W` is nonzero in the algebraic closure of the residue
field. -/
lemma natCast_ne_zero_algebraicClosure {W : Type u} [CommRing W] [IsLocalRing W] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : W)) : (ℓ : AlgebraicClosure (ResidueField W)) ≠ 0 := by
  have h := (hℓ.map (IsLocalRing.residue W)).map
    (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W)))
  simp only [map_natCast] at h
  exact h.ne_zero

/-- Reduction of integral points of a Néron model is restriction of sections along the
geometric special point. -/
lemma specialPointsHom_eq_commRestrictPoints {W L : Type u} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field L] [Algebra W L] [IsFractionRing W L]
    {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A) :
    N.specialPointsHom = commRestrictPoints (geometricSpecialPoint W) N.group := by
  refine MonoidHom.ext fun x => ?_
  rw [N.specialPointsHom_apply]
  rfl

end SpecialFibre

section Presentation

/-- The quotient map of the base change of a split semiabelian presentation is the base change
of its quotient map. -/
lemma presentation_baseChange_quotientMap {k k' : Type u} [Field k] [Field k'] [IsAlgClosed k']
    {G : CommGroupScheme (Spec (CommRingCat.of k))} (P : SplitSemiabelianPresentation G)
    (b : Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k)) :
    (P.baseChange b).quotientMap = (CommGroupScheme.baseChange b).map P.quotientMap := by
  unfold SplitSemiabelianPresentation.baseChange
  rfl

/-- For a local homomorphism `W → W₁` of local rings with algebraic residue field extension,
there is an isomorphism `φ` between the spectra of the algebraic closures of the residue fields
compatible with the geometric special points. -/
lemma exists_isIso_geometricSpecialPoint_eq {W W₁ : Type u} [CommRing W] [IsLocalRing W]
    [CommRing W₁] [IsLocalRing W₁] [Algebra W W₁] [IsLocalHom (algebraMap W W₁)]
    [Algebra.IsAlgebraic (ResidueField W) (ResidueField W₁)] :
    ∃ φ : Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))) ⟶
        Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))),
      IsIso φ ∧ geometricSpecialPoint W = (φ ≫ geometricSpecialPoint W₁) ≫
        Spec.algebraMap W W₁ := by
  let σ : AlgebraicClosure (ResidueField W₁) ≃ₐ[ResidueField W]
      AlgebraicClosure (ResidueField W) :=
    IsAlgClosure.equivOfAlgebraic (ResidueField W) (ResidueField W₁) _ _
  have : IsIso (CommRingCat.ofHom (σ : AlgebraicClosure (ResidueField W₁) →+*
      AlgebraicClosure (ResidueField W))) :=
    σ.toRingEquiv.toCommRingCatIso.isIso_hom
  refine ⟨Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure (ResidueField W₁) →+*
      AlgebraicClosure (ResidueField W))), inferInstance, ?_⟩
  simp only [geometricSpecialPoint, Spec.algebraMap, Category.assoc, ← Spec.map_comp]
  congr 1
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
    Function.comp_apply, RingHom.coe_coe]
  rw [← IsScalarTower.algebraMap_apply W W₁ (ResidueField W₁),
    IsScalarTower.algebraMap_apply W (ResidueField W) (ResidueField W₁),
    ← IsScalarTower.algebraMap_apply (ResidueField W) (ResidueField W₁)
      (AlgebraicClosure (ResidueField W₁)), AlgEquiv.commutes]

end Presentation

section Special

open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp
  rationalPointMap_postcompPoints rationalPointMap_injective)

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {W₁ L' : Type u} [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
  [Field L'] [Algebra W₁ L'] [IsFractionRing W₁ L'] [Algebra L L'] [Algebra W W₁]
  [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L']
  {A : AbelianScheme (Spec (CommRingCat.of L))} {N : NeronModel W L A}
  {N' : NeronModel W₁ L' ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A)}
  {F : (CommGroupScheme.baseChange (Spec.algebraMap W W₁)).obj N.group ⟶ N'.group}
  (φ : Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))) ⟶
    Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))
  (hg : geometricSpecialPoint W = (φ ≫ geometricSpecialPoint W₁) ≫ Spec.algebraMap W W₁)

omit [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L'] in
/-- The special comparison on points: reduction of the integral points of `N`, followed by the
special comparison of `F`, is the map of integral points induced by `F`, followed by reduction
for `N'` and restriction along `φ`. -/
lemma postcompPoints_specialComparison_comp_specialPointsHom :
    (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
        (specialComparison (Spec.algebraMap W W₁) F φ hg))).comp N.specialPointsHom =
      (commRestrictPoints φ N'.geometricSpecialFibre).comp
        (N'.specialPointsHom.comp (pointsMap (Spec.algebraMap W W₁) F)) := by
  rw [specialPointsHom_eq_commRestrictPoints N, specialPointsHom_eq_commRestrictPoints N']
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, postcompPoints_apply]
  exact commRestrictPoints_specialComparison _ F φ hg x

omit [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L'] in
/-- **The special comparison on Tate modules.** Reduction of the integral points of `N` to the
geometric special fibre, followed by the special comparison of `F`, agrees on rational Tate
modules with the map of integral points induced by `F`, followed by reduction for `N'` and
restriction along `φ`. -/
theorem rationalPointMap_specialComparison (ℓ : ℕ) [Fact ℓ.Prime]
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of W)))) ℓ) :
    rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
        (specialComparison (Spec.algebraMap W W₁) F φ hg)))
        (rationalPointMap ℓ N.specialPointsHom w) =
      rationalPointMap ℓ (commRestrictPoints φ N'.geometricSpecialFibre)
        (rationalPointMap ℓ N'.specialPointsHom
          (rationalPointMap ℓ (pointsMap (Spec.algebraMap W W₁) F) w)) := by
  have h := congrArg (fun f => rationalPointMap ℓ f w)
    (postcompPoints_specialComparison_comp_specialPointsHom φ hg (N := N) (N' := N') (F := F))
  simp only [rationalPointMap_comp, LinearMap.comp_apply] at h
  exact h

/-- The map of integral points induced by `F` is injective: after restriction to a geometric
point of `Spec L'` it is the injective restriction of integral points of `N`. -/
lemma pointsMap_injective
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) :
    Function.Injective (pointsMap (Spec.algebraMap W W₁) F) := by
  intro x y h
  apply N.geometricPointsHom_injective (t ≫ Spec.algebraMap L L')
  rw [← geometricPointsHom_pointsMap hF t x, ← geometricPointsHom_pointsMap hF t y, h]

/-- **The fixed-part comparison under base change.** If the fixed vector `v'` over `L'` maps to
the fixed vector `v` over `L` under the base change comparison, then the integral-point vector
of `v'` is the image under `pointsMap F` of that of `v`. -/
theorem fixedTateEquiv_baseChange
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
      torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale
      ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu')
    (hv : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ v' =
      (v : Tate.PrimeAdic.Rational A (Over.mk (t ≫ Spec.algebraMap L L')) ℓ)) :
    N'.fixedTateEquiv t ℓ hu' v' =
      rationalPointMap ℓ (pointsMap (Spec.algebraMap W W₁) F)
        (N.fixedTateEquiv (t ≫ Spec.algebraMap L L') ℓ hu v) := by
  apply rationalPointMap_injective ℓ (N'.geometricPointsHom_injective t)
  apply (Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ).injective
  rw [rationalBaseChange_geometricPointsHom_pointsMap hF t ℓ,
    N.rationalPointMap_geometricPointsHom_fixedTateEquiv,
    N'.rationalPointMap_geometricPointsHom_fixedTateEquiv, hv]

/-- A fixed vector over `L` at `t ≫ (Spec L' ⟶ Spec L)` comes, under the base change
comparison, from a vector over `L'` at `t` that is fixed by the fundamental group of `Spec L'`:
the image of its integral-point vector under `pointsMap F`. -/
lemma exists_rationalFixed_rationalBaseChange
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
      torsionFiniteEtale A ℓ hu) :
    ∃ y ∈ Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale
        ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu',
      Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ y =
        (v : Tate.PrimeAdic.Rational A (Over.mk (t ≫ Spec.algebraMap L L')) ℓ) :=
  ⟨_, rationalPointMap_geometricPointsHom_mem_rationalFixed N' t ℓ hu' _,
    (rationalBaseChange_geometricPointsHom_pointsMap hF t ℓ _).trans
      (N.rationalPointMap_geometricPointsHom_fixedTateEquiv _ ℓ hu v)⟩

omit [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L'] in
/-- The special comparison of `F` restricts to the relative identity components: there is a
homomorphism `ψ : J ⟶ J'_φ` compatible with the inclusions. -/
lemma exists_identityComponent_comparison
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    {J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i')) :
    ∃ ψ : J ⟶ (CommGroupScheme.baseChange φ).obj J',
      ψ ≫ (CommGroupScheme.baseChange φ).map i' =
        i ≫ specialComparison (Spec.algebraMap W W₁) F φ hg := by
  have : GeometricallyConnected J'.X.hom := identityComponent_geometricallyConnected N' i' hi'
  obtain ⟨ψ₀, hψ₀⟩ := hi.exists_comp_eq (hi'.baseChange φ)
    (CommGroupScheme.groupHom (specialComparison (Spec.algebraMap W W₁) F φ hg))
  exact ⟨Additive.ofMul ψ₀, congrArg Additive.ofMul hψ₀⟩

variable [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
  [HenselianLocalRing W₁] [IsSepClosed (ResidueField W₁)]

/-- Over strictly Henselian bases, the special comparison of `F` is injective on rational Tate
modules: precomposed with the bijective reduction of `N`, it is the injective composite of the
map of points induced by `F`, the reduction of `N'` and restriction along the isomorphism `φ`. -/
theorem rationalPointMap_specialComparison_injective [IsIso φ]
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L'))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W)) (hℓ' : IsUnit (ℓ : W₁)) :
    Function.Injective (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _))
      (CommGroupScheme.groupHom (specialComparison (Spec.algebraMap W W₁) F φ hg)))) := by
  intro a c h
  obtain ⟨a₀, rfl⟩ := (N.specialTateEquiv ℓ hℓ).surjective a
  obtain ⟨c₀, rfl⟩ := (N.specialTateEquiv ℓ hℓ).surjective c
  rw [N.specialTateEquiv_apply, N.specialTateEquiv_apply, rationalPointMap_specialComparison,
    rationalPointMap_specialComparison] at h
  have h₁ := rationalPointMap_injective ℓ
    (commRestrictPoints_bijective φ N'.geometricSpecialFibre).1 h
  rw [← N'.specialTateEquiv_apply ℓ hℓ', ← N'.specialTateEquiv_apply ℓ hℓ'] at h₁
  rw [rationalPointMap_injective ℓ (pointsMap_injective hF t)
    ((N'.specialTateEquiv ℓ hℓ').injective h₁)]

/-- **The comparison of identity components is injective on Tate modules.** Let `ψ : J ⟶ J'_φ`
be compatible with the special comparison of `F` and the inclusions of the relative identity
components. Then the rational Tate map of `ψ` is injective. -/
theorem rationalMap_injective_of_comp_eq [IsIso φ]
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {Ω : Type u} [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L'))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W)) (hℓ' : IsUnit (ℓ : W₁))
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    {J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (i' : J' ⟶ N'.geometricSpecialFibre) (ψ : J ⟶ (CommGroupScheme.baseChange φ).obj J')
    (hψ : ψ ≫ (CommGroupScheme.baseChange φ).map i' =
      i ≫ specialComparison (Spec.algebraMap W W₁) F φ hg) :
    Function.Injective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom ψ)) := by
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
  have hpost : (postcompPoints (Over.mk (𝟙 _))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map i'))).comp
        (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom ψ)) =
      (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg))).comp
        (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i)) := by
    rw [postcompPoints_comp_comp, postcompPoints_comp_comp, hψ]
  have e : (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map i')))).comp
        (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom ψ))) =
      (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg)))).comp
        (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i))) := by
    rw [← rationalPointMap_comp, ← rationalPointMap_comp, hpost]
  intro a c h
  rw [← rationalPointMap_postcompPoints] at h
  have ha := LinearMap.congr_fun e a
  have hc := LinearMap.congr_fun e c
  simp only [LinearMap.comp_apply] at ha hc
  rw [h] at ha
  exact rationalPointMap_injective ℓ
    (NeronModel.postcompPoints_injective_of_isOpenImmersion (CommGroupScheme.groupHom i) _)
    (rationalPointMap_specialComparison_injective φ hg hF t ℓ hℓ hℓ' (ha.symm.trans hc))

/-- **Specialization under base change** (the key compatibility). Let `ψ : J ⟶ J'_φ` be
compatible with the special comparison of `F`. If the fixed vector `v'` over `L'` maps to the
fixed vector `v` over `L` under the base change comparison, then the rational Tate map of `ψ`
sends the specialization of `v` in `V_ℓ(J)` to the restriction along `φ` of the
specialization of `v'` in `V_ℓ(J')`. -/
theorem inertiaInvariantTateEquiv_baseChange [IsIso φ]
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    {J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i'))
    (ψ : J ⟶ (CommGroupScheme.baseChange φ).obj J')
    (hψ : ψ ≫ (CommGroupScheme.baseChange φ).map i' =
      i ≫ specialComparison (Spec.algebraMap W W₁) F φ hg)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W)) (hℓ' : IsUnit (ℓ : W₁))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
      torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale
      ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu')
    (hv : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ v' =
      (v : Tate.PrimeAdic.Rational A (Over.mk (t ≫ Spec.algebraMap L L')) ℓ)) :
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ψ)
        (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v) =
      rationalPointMap ℓ (commRestrictPoints φ J')
        (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v') := by
  have : IsOpenImmersion (CommGroupScheme.groupHom i').hom.hom.left := hi'.isOpenImmersion
  have hpost : (postcompPoints (Over.mk (𝟙 _))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map i'))).comp
        (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom ψ)) =
      (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg))).comp
        (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i)) := by
    rw [postcompPoints_comp_comp, postcompPoints_comp_comp, hψ]
  have e : (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _))
        (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map i')))).comp
        (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom ψ))) =
      (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg)))).comp
        (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i))) := by
    rw [← rationalPointMap_comp, ← rationalPointMap_comp, hpost]
  have hL : N.identityComponentTateEquiv ℓ i hi
        (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v) =
      N.specialTateEquiv ℓ hℓ (N.fixedTateEquiv (t ≫ Spec.algebraMap L L') ℓ hu v) := by
    simp only [NeronModel.inertiaInvariantTateEquiv, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  have hR : N'.identityComponentTateEquiv ℓ i' hi'
        (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v') =
      N'.specialTateEquiv ℓ hℓ' (N'.fixedTateEquiv t ℓ hu' v') := by
    simp only [NeronModel.inertiaInvariantTateEquiv, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  apply rationalPointMap_injective ℓ (postcompPoints_baseChange_injective φ i'
    (NeronModel.postcompPoints_injective_of_isOpenImmersion (CommGroupScheme.groupHom i') _))
  rw [← rationalPointMap_postcompPoints]
  calc _ = rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg)))
          (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i))
            (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v)) :=
        LinearMap.congr_fun e _
    _ = rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom
          (specialComparison (Spec.algebraMap W W₁) F φ hg)))
          (rationalPointMap ℓ N.specialPointsHom
            (N.fixedTateEquiv (t ≫ Spec.algebraMap L L') ℓ hu v)) := by
        rw [← N.identityComponentTateEquiv_apply ℓ i hi, hL, N.specialTateEquiv_apply]
    _ = rationalPointMap ℓ (commRestrictPoints φ N'.geometricSpecialFibre)
          (rationalPointMap ℓ N'.specialPointsHom
            (rationalPointMap ℓ (pointsMap (Spec.algebraMap W W₁) F)
              (N.fixedTateEquiv (t ≫ Spec.algebraMap L L') ℓ hu v))) :=
        rationalPointMap_specialComparison φ hg ℓ _
    _ = rationalPointMap ℓ (commRestrictPoints φ N'.geometricSpecialFibre)
          (rationalPointMap ℓ N'.specialPointsHom (N'.fixedTateEquiv t ℓ hu' v')) := by
        rw [fixedTateEquiv_baseChange hF t ℓ hu hu' v v' hv]
    _ = rationalPointMap ℓ (commRestrictPoints φ N'.geometricSpecialFibre)
          (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i'))
            (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v')) := by
        rw [← N'.specialTateEquiv_apply ℓ hℓ', ← hR, N'.identityComponentTateEquiv_apply]
    _ = _ := (rationalPointMap_postcompPoints_baseChange φ i' ℓ _).symm

/-- **Vanishing transfers along the comparison.** In the situation of
`inertiaInvariantTateEquiv_baseChange`, if a homomorphism `q'` out of `J'` kills the
specialization of `v'` on rational Tate modules, then `ψ` followed by the base change of `q'`
along `φ` kills the specialization of `v`. -/
theorem rationalMap_comp_baseChange_eq_zero [IsIso φ]
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    {J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i'))
    (ψ : J ⟶ (CommGroupScheme.baseChange φ).obj J')
    (hψ : ψ ≫ (CommGroupScheme.baseChange φ).map i' =
      i ≫ specialComparison (Spec.algebraMap W W₁) F φ hg)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W)) (hℓ' : IsUnit (ℓ : W₁))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
      torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale
      ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu')
    (hv : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ v' =
      (v : Tate.PrimeAdic.Rational A (Over.mk (t ≫ Spec.algebraMap L L')) ℓ))
    {B' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (q' : J' ⟶ B')
    (hK : GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q')
      (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v') = 0) :
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
        (CommGroupScheme.groupHom (ψ ≫ (CommGroupScheme.baseChange φ).map q'))
        (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v) = 0 := by
  have hC := inertiaInvariantTateEquiv_baseChange φ hg hF i hi i' hi' ψ hψ t ℓ hℓ hℓ' hu hu'
    v v' hv
  calc _ = rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _))
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map q')))
          (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom ψ))
            (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v)) := by
        rw [← rationalPointMap_postcompPoints, ← postcompPoints_comp_comp,
          rationalPointMap_comp, LinearMap.comp_apply]
    _ = rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _))
          (CommGroupScheme.groupHom ((CommGroupScheme.baseChange φ).map q')))
          (rationalPointMap ℓ (commRestrictPoints φ J')
            (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v')) := by
        rw [rationalPointMap_postcompPoints ℓ _ (CommGroupScheme.groupHom ψ), hC]
    _ = rationalPointMap ℓ (commRestrictPoints φ B')
          (rationalPointMap ℓ (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom q'))
            (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v')) :=
        rationalPointMap_postcompPoints_baseChange φ q' ℓ _
    _ = 0 := by rw [rationalPointMap_postcompPoints, hK, map_zero]

/-- **The kernel form at `L` from the kernel form at `L'`, for given comparison data.** Let
`ψ : J ⟶ J'_φ` be compatible with the special comparison of `F`, let `P'` be a split
semiabelian presentation of `J'` and assume `TateInjectiveSemiabelianKernelStatement`. If the
quotient map of `P'` kills the specialization of `v'`, then every homomorphism from `J` to an
abelian variety kills the specialization of `v`. -/
theorem rationalMap_eq_zero_of_baseChange (hD2 : TateInjectiveSemiabelianKernelStatement.{u})
    [IsIso φ]
    (hF : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W₁ L')).map F =
        (genericBaseChangeIso N N').hom)
    {J : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i))
    {J' : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W₁))))}
    (i' : J' ⟶ N'.geometricSpecialFibre)
    (hi' : GroupScheme.IsRelativeIdentityComponent N'.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i'))
    (P' : SplitSemiabelianPresentation J')
    (ψ : J ⟶ (CommGroupScheme.baseChange φ).obj J')
    (hψ : ψ ≫ (CommGroupScheme.baseChange φ).map i' =
      i ≫ specialComparison (Spec.algebraMap W W₁) F φ hg)
    (B : AbelianScheme (Spec (CommRingCat.of (AlgebraicClosure (ResidueField W)))))
    (q : J ⟶ B.toCommGroupScheme)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L')) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W)) (hℓ' : IsUnit (ℓ : W₁))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L), ⊤)))
    (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)))
    (v : Tate.PrimeAdic.rationalFixed (t ≫ Spec.algebraMap L L') (geometricFiberFinite _)
      torsionFiniteEtale A ℓ hu)
    (v' : Tate.PrimeAdic.rationalFixed t (geometricFiberFinite t) torsionFiniteEtale
      ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A) ℓ hu')
    (hv : Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ v' =
      (v : Tate.PrimeAdic.Rational A (Over.mk (t ≫ Spec.algebraMap L L')) ℓ))
    (hK : GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom P'.quotientMap)
      (N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v') = 0) :
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)
      (N.inertiaInvariantTateEquiv (t ≫ Spec.algebraMap L L') ℓ hℓ hu i hi v) = 0 := by
  obtain ⟨hsm, hqc, hconn⟩ := identityComponent_smooth_quasiCompact_connected N i hi
  have h0 := rationalMap_comp_baseChange_eq_zero φ hg hF i hi i' hi' ψ hψ t ℓ hℓ hℓ' hu hu' v
    v' hv P'.quotientMap hK
  rw [← presentation_baseChange_quotientMap P' φ] at h0
  have hinj := rationalMap_injective_of_comp_eq φ hg hF t ℓ hℓ hℓ' i hi i' ψ hψ
  exact hD2 (AlgebraicClosure (ResidueField W)) ℓ (natCast_ne_zero_algebraicClosure hℓ) J
    ((CommGroupScheme.baseChange φ).obj J') hsm hqc hconn (P'.baseChange φ) ψ hinj B q _ h0

end Special

section Main

open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp
  rationalPointMap_postcompPoints)

/-- **The kernel form of the orthogonality theorem descends along a finite separable
extension.** Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`,
`L'/L` a finite separable extension, and `W₁` a strictly Henselian discrete valuation ring
with fraction field `L'`, local over `W` with algebraic residue field extension. Let `N` be a
Néron model of `A` over `W` and `N'` a Néron model of `A_{L'}` over `W₁` whose geometric
special identity component is semiabelian. Assuming the vanishing statement
`TateInjectiveSemiabelianKernelStatement`, if `N'` satisfies the kernel form of the
orthogonality theorem, so does `N`. -/
theorem orthogonalityKernel_of_baseChange (hD2 : TateInjectiveSemiabelianKernelStatement.{u})
    {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    {W₁ L' : Type u} [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
    [HenselianLocalRing W₁] [IsSepClosed (ResidueField W₁)]
    [Field L'] [Algebra W₁ L'] [IsFractionRing W₁ L'] [Algebra L L'] [Module.Finite L L']
    [Algebra.IsSeparable L L'] [Algebra W W₁] [IsLocalHom (algebraMap W W₁)]
    [Algebra.IsAlgebraic (ResidueField W) (ResidueField W₁)]
    [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L']
    {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)
    (N' : NeronModel W₁ L' ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A))
    (hN' : N'.HasGeometricSemiabelianReduction) (hK : N'.OrthogonalityKernel) :
    N.OrthogonalityKernel := by
  intro ℓ _ hℓ J i hi B q Ω _ _ s hu v hv
  obtain ⟨J', i', hi', ⟨P'⟩⟩ := hN'
  obtain ⟨F, hF⟩ := exists_baseChangeHom N N'
  obtain ⟨t, rfl⟩ : ∃ t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L'),
      t ≫ Spec.algebraMap L L' = s :=
    ⟨(fieldExtensionCoverPoint L L' s).left, Over.w (fieldExtensionCoverPoint L L' s)⟩
  have hℓ' : IsUnit (ℓ : W₁) := by simpa using hℓ.map (algebraMap W W₁)
  have hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of L'), ⊤)) := fun m =>
    Tate.isUnit_natCast_pullback (Spec.algebraMap L L') (ℓ ^ m) (hu m)
  obtain ⟨y, hyfix, hy⟩ := exists_rationalFixed_rationalBaseChange hF t ℓ hu hu' v
  have hyaug := mem_augmentation_of_rationalBaseChange A t ℓ hu hu' y
    (by rw [hy]; exact v.2) (by rw [hy]; exact hv)
  obtain ⟨φ, _, hg⟩ := exists_isIso_geometricSpecialPoint_eq (W := W) (W₁ := W₁)
  obtain ⟨ψ, hψ⟩ := exists_identityComponent_comparison φ hg (F := F) i hi i' hi'
  have hK' := hK ℓ hℓ' J' i' hi' P'.quotient P'.quotientMap Ω t hu' ⟨y, hyfix⟩ hyaug
  exact rationalMap_eq_zero_of_baseChange φ hg hD2 hF i hi i' hi' P' ψ hψ B q t ℓ hℓ hℓ' hu hu'
    v ⟨y, hyfix⟩ hy hK'

end Main

end Langlands.AbelianScheme.NeronBaseChange

namespace Langlands.AbelianScheme

/-- **Descent of the kernel form of the orthogonality theorem along a finite separable
extension.** Assume `TateInjectiveSemiabelianKernelStatement`. Let `W → W₁` be a local
homomorphism of strictly Henselian discrete valuation rings with fraction fields `L` and `L'`,
compatible with a finite separable extension `L'/L`, whose residue field extension is
algebraic. Let `N` be a Néron model over `W` of an abelian variety `A` over `L`, and `N'` a
Néron model over `W₁` of `A_{L'}` whose geometric special fibre has semiabelian identity
component. If `N'` satisfies the kernel form `NeronModel.OrthogonalityKernel` of
Grothendieck's orthogonality theorem, so does `N`. -/
def NeronModelBaseChangeOrthogonalityKernelStatement : Prop :=
  TateInjectiveSemiabelianKernelStatement.{u} →
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (W₁ L' : Type u) [CommRing W₁] [IsDomain W₁] [IsDiscreteValuationRing W₁]
    [HenselianLocalRing W₁] [IsSepClosed (ResidueField W₁)]
    [Field L'] [Algebra W₁ L'] [IsFractionRing W₁ L'] [Algebra L L'] [Module.Finite L L']
    [Algebra.IsSeparable L L'] [Algebra W W₁] [IsLocalHom (algebraMap W W₁)]
    [Algebra.IsAlgebraic (ResidueField W) (ResidueField W₁)]
    [Algebra W L'] [IsScalarTower W W₁ L'] [IsScalarTower W L L']
    (A : AbelianScheme (Spec (CommRingCat.of L))) (N : NeronModel W L A)
    (N' : NeronModel W₁ L' ((AbelianScheme.baseChange (Spec.algebraMap L L')).obj A)),
    N'.HasGeometricSemiabelianReduction → N'.OrthogonalityKernel → N.OrthogonalityKernel

/-- Proof of `NeronModelBaseChangeOrthogonalityKernelStatement`, by
`NeronBaseChange.orthogonalityKernel_of_baseChange`. -/
theorem neronModelBaseChangeOrthogonalityKernel :
    NeronModelBaseChangeOrthogonalityKernelStatement.{u} := by
  intro hD2 W L _ _ _ _ _ _ _ _ W₁ L' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A N N' hN' hK
  exact NeronBaseChange.orthogonalityKernel_of_baseChange hD2 N N' hN' hK

end Langlands.AbelianScheme
