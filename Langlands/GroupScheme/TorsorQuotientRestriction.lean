import Langlands.GroupScheme.TorsorQuotient
import Langlands.GroupScheme.TorsorPseudofunctor
import Langlands.GroupScheme.TorsorTwistPullback

/-! # Restriction of quotient objects on the big site -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.QuotientObject

open TwistBaseChange

variable {S T U : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z]

section Comparison

variable (b : T ⟶ S) (c : U ⟶ T) (d : U ⟶ S) (e : c ≫ b = d)

/-- Compare the iterated pullback of the target with its pullback along a
specified composite. -/
def targetComparison :
    (Over.pullback c).obj ((Over.pullback b).obj Z) ≅ (Over.pullback d).obj Z :=
  (Over.pullbackComp c b).symm.app Z ≪≫ eqToIso (congrArg (fun f => (Over.pullback f).obj Z) e)

@[reassoc] lemma targetComparison_fst :
    (targetComparison Z b c d e).hom.left ≫ Limits.pullback.fst Z.hom d =
      Limits.pullback.fst ((Over.pullback b).obj Z).hom c ≫ Limits.pullback.fst Z.hom b := by
  subst d
  simp [targetComparison, Over.pullbackComp, CategoryTheory.conjugateIsoEquiv,
    Adjunction.comp_counit_app]

lemma point_comp (W : Over U) (x : W ⟶ (Over.pullback c).obj ((Over.pullback b).obj Z)) :
    point b Z ((Over.map c).obj W) (point c ((Over.pullback b).obj Z) W x) =
      (Over.mapComp c b).inv.app W ≫ point (c ≫ b) Z W
        (x ≫ (targetComparison Z b c (c ≫ b) rfl).hom) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ Limits.pullback.fst _ _) ≫ Limits.pullback.fst _ _ =
    𝟙 _ ≫ (x.left ≫ (targetComparison Z b c (c ≫ b) rfl).hom.left) ≫ Limits.pullback.fst _ _
  rw [Category.id_comp, Category.assoc, Category.assoc, targetComparison_fst]

lemma targetComparison_smul (W : Over U) (g : W ⟶ ((baseChange d).obj G).X)
    (x : W ⟶ (Over.pullback c).obj ((Over.pullback b).obj Z)) :
    letI := TwistBaseChange.action b G Z
    letI := TwistBaseChange.action c ((baseChange b).obj G) ((Over.pullback b).obj Z)
    letI := TwistBaseChange.action d G Z
    ((g ≫ (Descent.pullbackComparison b c d e G).inv.hom.hom) • x) ≫
      (targetComparison Z b c d e).hom =
        g • (x ≫ (targetComparison Z b c d e).hom) := by
  subst d
  let := TwistBaseChange.action b G Z
  let := TwistBaseChange.action c ((baseChange b).obj G) ((Over.pullback b).obj Z)
  let := TwistBaseChange.action (c ≫ b) G Z
  let g' : W ⟶ ((baseChange c).obj ((baseChange b).obj G)).X :=
    g ≫ (Descent.pullbackComparison b c (c ≫ b) rfl G).inv.hom.hom
  have hg : g' ≫ (baseChangeCompIso b c G).inv.hom.hom = g := by
    simp [g', Descent.pullbackComparison, ← Grp.comp_hom_hom]
  apply (point (c ≫ b) Z W).injective
  apply (cancel_epi ((Over.mapComp c b).inv.app W)).mp
  rw [← point_comp, point_smul c ((baseChange b).obj G), point_smul b G,
    point_comp, point_smul (c ≫ b) G, ModObj.comp_smul]
  have h := baseChangePointsEquiv_base_comp b c G W g'
  rw [hg] at h
  congr 1

end Comparison

variable {X Y Y' : Over S}

attribute [local instance] TwistBaseChange.action

/-- Quotient objects for the pulled-back action on a test scheme. -/
abbrev Fiber (X : Over S) :=
  letI := TwistBaseChange.action X.hom G Z
  QuotientObject ((baseChange X.hom).obj G) ((Over.pullback X.hom).obj Z)

/-- Restrict the torsor and transport its map along the comparison of targets. -/
def restrict (f : X ⟶ Y) (A : Fiber G Z Y) : Fiber G Z X := by
  letI := TwistBaseChange.action Y.hom G Z
  letI := TwistBaseChange.action X.hom G Z
  letI := TwistBaseChange.action f.left ((baseChange Y.hom).obj G) ((Over.pullback Y.hom).obj Z)
  let a := A.a.pullback f.left
  refine ⟨(FppfTorsor.reindex G f).obj A.P,
    a.hom ≫ (targetComparison Z Y.hom f.left X.hom (Over.w f)).hom, ?_⟩
  intro W g p
  rw [← Category.assoc, ← Category.assoc p, changeGroup_smul,
    a.equivariant, targetComparison_smul]

@[reassoc] lemma restrict_fst (f : X ⟶ Y) (A : Fiber G Z Y) :
    (restrict G Z f A).a.hom.left ≫ Limits.pullback.fst Z.hom X.hom =
      projection G f A.P ≫ A.a.hom.left ≫ Limits.pullback.fst Z.hom Y.hom := by
  change (((Over.pullback f.left).map A.a.hom).left ≫
    (targetComparison Z Y.hom f.left X.hom (Over.w f)).hom.left) ≫
      Limits.pullback.fst Z.hom X.hom = _
  rw [Category.assoc, targetComparison_fst, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ Limits.pullback.fst Z.hom Y.hom)
    (Limits.pullback.lift_fst _ _ _)

/-- Equality after projection to the original target suffices to lift a torsor arrow. -/
def homMk {A B : Fiber G Z X} (e : A.P ⟶ B.P)
    (he : e.iso.hom.left ≫ B.a.hom.left ≫ Limits.pullback.fst Z.hom X.hom =
      A.a.hom.left ≫ Limits.pullback.fst Z.hom X.hom) : A ⟶ B where
  e := e
  comm := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact (Category.assoc _ _ _).trans he
    · exact (Over.w _).trans (Over.w _).symm

lemma comm_left {A B : Fiber G Z X} (f : A ⟶ B) :
    f.e.iso.hom.left ≫ B.a.hom.left = A.a.hom.left :=
  congrArg (fun v => v.left) f.comm

/-- Restriction on the quotient groupoids lifts restriction of torsors. -/
def reindex (f : X ⟶ Y) : Fiber G Z Y ⥤ Fiber G Z X where
  obj := restrict G Z f
  map {A B} v := homMk G Z ((FppfTorsor.reindex G f).map v.e) (by
    rw [restrict_fst, restrict_fst, reindex_map_projection_assoc, ← Category.assoc v.e.iso.hom.left,
      comm_left G Z v])
  map_id A := Hom.ext ((FppfTorsor.reindex G f).map_id A.P)
  map_comp v w := Hom.ext ((FppfTorsor.reindex G f).map_comp v.e w.e)

/-- Identity restriction, over the identity comparison of torsors. -/
def reindexId (X : Over S) : reindex G Z (𝟙 X) ≅ 𝟭 (Fiber G Z X) :=
  NatIso.ofComponents (fun A => (Groupoid.isoEquivHom _ _).symm
    (homMk G Z (A := restrict G Z (𝟙 X) A) (B := A) (reindexIdHom G X A.P) (by
      rw [restrict_fst, reindexIdHom_left]))) (by
        intro A B v
        exact Hom.ext ((FppfTorsor.reindexId G X).hom.naturality v.e))

/-- Composition of restrictions, over the composition comparison of torsors. -/
def reindexComp (f : X ⟶ Y) (g : Y ⟶ Y') :
    reindex G Z g ⋙ reindex G Z f ≅ reindex G Z (f ≫ g) :=
  NatIso.ofComponents (fun A => (Groupoid.isoEquivHom _ _).symm
    (homMk G Z (A := restrict G Z f (restrict G Z g A)) (B := restrict G Z (f ≫ g) A)
      (reindexCompHom G f g A.P) (by
        rw [restrict_fst, restrict_fst, restrict_fst, reindexComp_projection_assoc]
        rfl))) (by
          intro A B v
          exact Hom.ext ((FppfTorsor.reindexComp G f g).hom.naturality v.e))

private lemma eqToHom_e (f g : X ⟶ Y) (h : f = g) (A : Fiber G Z Y) :
    ((eqToHom (congrArg (reindex G Z) h)).app A).e =
      (eqToHom (congrArg (FppfTorsor.reindex G) h)).app A.P := by
  subst g
  rfl

variable {W : Over S}

lemma reindex_associativity (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Y') :
    (reindexComp G Z f (g ≫ h)).inv ≫
      Functor.whiskerRight (reindexComp G Z g h).inv _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (reindexComp G Z f g).hom ≫ (reindexComp G Z (f ≫ g) h).hom =
      eqToHom (congrArg (reindex G Z) (Category.assoc f g h).symm) := by
  apply NatTrans.ext
  funext A
  apply Hom.ext
  rw [eqToHom_e G Z _ _ (Category.assoc f g h).symm]
  exact NatTrans.congr_app (FppfTorsor.reindex_associativity G f g h) A.P

lemma reindex_left_unitality (f : X ⟶ Y) :
    (reindexComp G Z f (𝟙 Y)).inv ≫
      Functor.whiskerRight (reindexId G Z Y).hom (reindex G Z f) ≫ (Functor.leftUnitor _).hom =
      eqToHom (congrArg (reindex G Z) (Category.comp_id f)) := by
  apply NatTrans.ext
  funext A
  apply Hom.ext
  rw [eqToHom_e G Z _ _ (Category.comp_id f)]
  exact NatTrans.congr_app (FppfTorsor.reindex_left_unitality G f) A.P

lemma reindex_right_unitality (f : X ⟶ Y) :
    (reindexComp G Z (𝟙 X) f).inv ≫
      Functor.whiskerLeft (reindex G Z f) (reindexId G Z X).hom ≫ (Functor.rightUnitor _).hom =
      eqToHom (congrArg (reindex G Z) (Category.id_comp f)) := by
  apply NatTrans.ext
  funext A
  apply Hom.ext
  rw [eqToHom_e G Z _ _ (Category.id_comp f)]
  exact NatTrans.congr_app (FppfTorsor.reindex_right_unitality G f) A.P

/-- The quotient groupoids and their coherent restrictions. -/
def pseudofunctor : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Fiber G Z X.unop))
    (fun f => (reindex G Z f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (reindexId G Z X.unop))
    (fun f g => Cat.Hom.isoMk (reindexComp G Z g.unop f.unop).symm)
    (fun f g h => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_associativity G Z h.unop g.unop f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_left_unitality G Z f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_right_unitality G Z f.unop)

/-- The quotient, with the same morphism universe as the classifying pseudofunctor. -/
def quotient : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
  Langlands.CategoryTheory.PseudofunctorHomLift.homLift.{u + 1} (pseudofunctor G Z)

instance quotient_isGroupoid (X : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((quotient G Z).obj X) := by
  change IsGroupoid (ULiftHom.{u+1} (Fiber G Z X.as.unop))
  exact isGroupoid_of_reflects_iso (ULiftHom.equiv (C := Fiber G Z X.as.unop)).inverse

end Langlands.GroupScheme.FppfTorsor.QuotientObject

namespace Langlands.GroupScheme.FppfTorsor

/-- Fppf descent for scheme torsors under an affine group scheme equipped
with a map to a scheme with action. -/
def QuotientStackStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom] (Z : Over S) [ModObj G.X Z],
    (QuotientObject.quotient G Z).IsStack (Scheme.fppfTopology.over S)

end Langlands.GroupScheme.FppfTorsor
