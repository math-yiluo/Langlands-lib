import Langlands.GroupScheme.TorsorPullbackComparison
import Langlands.CategoryTheory.Sites.PseudofunctorHomLift
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # The pseudofunctor of scheme torsors on the big site -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S) {W X Y Z : Over S}

/-- The fibre over a test scheme uses its actual pullback group. -/
abbrev Fiber (X : Over S) := FppfTorsor ((baseChange X.hom).obj G)

/-- Align the twice pulled back group with the group over the new test scheme. -/
abbrev groupComparison (f : X ⟶ Y) := Descent.pullbackComparison Y.hom f.left X.hom (Over.w f) G

/-- Restrict a torsor along an arrow of the big site. -/
def reindex (f : X ⟶ Y) : Fiber G Y ⥤ Fiber G X :=
  pullbackFunctor ((baseChange Y.hom).obj G) f.left ⋙ changeGroupFunctor (groupComparison G f)

/-- Projection to the scheme underlying the original torsor. -/
abbrev projection (f : X ⟶ Y) (P : Fiber G Y) : ((reindex G f).obj P).X.left ⟶ P.X.left :=
  Limits.pullback.fst P.X.hom f.left

@[reassoc (attr := simp)] lemma reindex_map_projection (f : X ⟶ Y) {P Q : Fiber G Y} (a : P ⟶ Q) :
    ((reindex G f).map a).iso.hom.left ≫ projection G f Q = projection G f P ≫ a.iso.hom.left :=
  Limits.pullback.lift_fst _ _ _

lemma hom_ext_projection (f : X ⟶ Y) {P : Fiber G Y} {Q : Fiber G X}
    {a b : Q ⟶ (reindex G f).obj P}
    (h : a.iso.hom.left ≫ projection G f P = b.iso.hom.left ≫ projection G f P) : a = b := by
  apply Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · exact h
  · exact (Over.w _).trans (Over.w _).symm

private lemma groupComparison_id (X : Over S) :
    groupComparison G (𝟙 X) = baseChangeIdIso ((baseChange X.hom).obj G) := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · unfold groupComparison
    rw [Descent.pullbackComparison_hom_fst, baseChangeIdIso_hom_left]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

@[reassoc] private lemma group_map_fst {A B : GroupScheme Y.left} (f : X ⟶ Y) (a : A ⟶ B) :
    ((baseChange f.left).map a).hom.hom.left ≫ Limits.pullback.fst B.X.hom f.left =
      Limits.pullback.fst A.X.hom f.left ≫ a.hom.hom.left :=
  Limits.pullback.lift_fst _ _ _

private lemma groupComparison_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (baseChange f.left).mapIso (groupComparison G g) ≪≫ groupComparison G f =
      Descent.pullbackComparison g.left f.left (f ≫ g).left rfl ((baseChange Z.hom).obj G) ≪≫
        groupComparison G (f ≫ g) := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · simp only [groupComparison, Iso.trans_hom, Functor.mapIso_hom, Grp.comp_hom_hom,
      Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
      Descent.pullbackComparison_hom_fst_assoc]
    rw [group_map_fst_assoc f, Descent.pullbackComparison_hom_fst]
  · exact (Over.w _).trans (Over.w _).symm

private def changeGroupCongr {T : Scheme.{u}} {A B : GroupScheme T} (P : FppfTorsor A)
    {e d : A ≅ B} (h : e = d) : Hom (P.changeGroup e) (P.changeGroup d) where
  iso := Iso.refl P.X
  equivariant := by subst d; exact Hom.equivariant (𝟙 (P.changeGroup e))

private def composeHom {T : Scheme.{u}} {A : GroupScheme T} {P Q R : FppfTorsor A}
    (a : Hom P Q) (b : Hom Q R) : Hom P R := (show P ⟶ Q from a) ≫ (show Q ⟶ R from b)

/-- Comparison for restriction along an identity, over the fixed test group. -/
def reindexIdHom (X : Over S) (P : Fiber G X) : Hom ((reindex G (𝟙 X)).obj P) P :=
  composeHom (changeGroupCongr _ (groupComparison_id G X)) P.pullbackId

/-- Comparison for restriction along a composite, over the fixed test group. -/
def reindexCompHom (f : X ⟶ Y) (g : Y ⟶ Z) (P : Fiber G Z) :
    Hom ((reindex G f).obj ((reindex G g).obj P)) ((reindex G (f ≫ g)).obj P) :=
  let A := (P.pullback g.left).pullback f.left
  let e := groupComparison G g
  let d := groupComparison G f
  let c := Descent.pullbackComparison g.left f.left (f ≫ g).left rfl ((baseChange Z.hom).obj G)
  let t := groupComparison G (f ≫ g)
  composeHom (((P.pullback g.left).changeGroupPullback e f.left).changeGroup d) <|
  composeHom (A.changeGroupTrans ((baseChange f.left).mapIso e) d) <|
  composeHom (changeGroupCongr A (groupComparison_comp G f g)) <|
  composeHom (A.changeGroupTrans c t).symm <|
    (P.pullbackComparison g.left f.left (f ≫ g).left rfl).changeGroup t

lemma reindexIdHom_left (X : Over S) (P : Fiber G X) :
    (reindexIdHom G X P).iso.hom.left = projection G (𝟙 X) P := by
  change ((𝟙 _ ≫ P.pullbackId.iso.hom).left) = _
  rw [Category.id_comp, pullbackId_hom_left]
  rfl

lemma reindexCompHom_left (f : X ⟶ Y) (g : Y ⟶ Z) (P : Fiber G Z) :
    (reindexCompHom G f g P).iso.hom.left = (P.pullbackCompIso g.left f.left).hom.left := by
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (P.pullbackCompIso g.left f.left).hom).left = _
  simp only [Category.id_comp]

private lemma comp_left {T : Scheme.{u}} {A : GroupScheme T} {P Q R : FppfTorsor A}
    (a : P ⟶ Q) (b : Q ⟶ R) :
    (a ≫ b).iso.hom.left = a.iso.hom.left ≫ b.iso.hom.left := rfl

private lemma id_left {T : Scheme.{u}} {A : GroupScheme T} (P : FppfTorsor A) :
    (Hom.iso (𝟙 P)).hom.left = 𝟙 P.X.left := rfl

@[reassoc (attr := simp)] lemma reindexComp_projection (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Fiber G Z) :
    (reindexCompHom G f g P).iso.hom.left ≫ projection G (f ≫ g) P =
      projection G f ((reindex G g).obj P) ≫ projection G g P := by
  rw [reindexCompHom_left]
  exact P.pullbackCompIso_hom_fst g.left f.left

/-- Restriction along the identity is naturally isomorphic to the identity. -/
def reindexId (X : Over S) : reindex G (𝟙 X) ≅ 𝟭 (Fiber G X) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (reindexIdHom G X P)) (by
    intro P Q a
    apply Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change ((reindex G (𝟙 X)).map a).iso.hom.left ≫ (reindexIdHom G X Q).iso.hom.left =
      (reindexIdHom G X P).iso.hom.left ≫ a.iso.hom.left
    rw [reindexIdHom_left, reindexIdHom_left, reindex_map_projection])

/-- Compare two restrictions over the fixed group with a single restriction. -/
def reindexComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    reindex G g ⋙ reindex G f ≅ reindex G (f ≫ g) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (reindexCompHom G f g P)) (by
    intro P Q a
    apply hom_ext_projection G (f ≫ g)
    change (((reindex G f).map ((reindex G g).map a)).iso.hom.left ≫
        (reindexCompHom G f g Q).iso.hom.left) ≫ projection G (f ≫ g) Q =
      ((reindexCompHom G f g P).iso.hom.left ≫ ((reindex G (f ≫ g)).map a).iso.hom.left) ≫
        projection G (f ≫ g) Q
    simp only [Category.assoc, reindexComp_projection, reindex_map_projection,
      reindex_map_projection_assoc, reindexComp_projection_assoc])

@[reassoc] private lemma reindexComp_hom_projection (f : X ⟶ Y) (g : Y ⟶ Z) (P : Fiber G Z) :
    ((reindexComp G f g).hom.app P).iso.hom.left ≫ projection G (f ≫ g) P =
      projection G f ((reindex G g).obj P) ≫ projection G g P :=
  reindexComp_projection G f g P

@[reassoc] private lemma reindexComp_inv_projection (f : X ⟶ Y) (g : Y ⟶ Z) (P : Fiber G Z) :
    ((reindexComp G f g).inv.app P).iso.hom.left ≫
        projection G f ((reindex G g).obj P) ≫ projection G g P =
      projection G (f ≫ g) P := by
  rw [← reindexComp_hom_projection, ← Category.assoc, ← comp_left, Iso.inv_hom_id_app,
    id_left, Category.id_comp]

@[reassoc] private lemma eqToHom_projection (f g : X ⟶ Y) (h : f = g) (P : Fiber G Y) :
    ((eqToHom (congrArg (reindex G) h)).app P).iso.hom.left ≫ projection G g P =
      projection G f P := by
  subst g
  rw [eqToHom_refl, NatTrans.id_app, id_left, Category.id_comp]

private lemma reindexId_hom_left (X : Over S) (P : Fiber G X) :
    ((reindexId G X).hom.app P).iso.hom.left = projection G (𝟙 X) P :=
  reindexIdHom_left G X P

lemma reindex_associativity (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (reindexComp G f (g ≫ h)).inv ≫
      Functor.whiskerRight (reindexComp G g h).inv _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (reindexComp G f g).hom ≫ (reindexComp G (f ≫ g) h).hom =
      eqToHom (congrArg (reindex G) (Category.assoc f g h).symm) := by
  apply NatTrans.ext
  funext P
  apply hom_ext_projection G ((f ≫ g) ≫ h)
  rw [eqToHom_projection _ _ _ (Category.assoc f g h).symm]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, comp_left, Category.assoc,
    reindexComp_hom_projection, reindexComp_hom_projection_assoc]
  have e := reindex_map_projection_assoc G f
    (Q := (reindex G g).obj ((reindex G h).obj P)) ((reindexComp G g h).inv.app P)
    (projection G g ((reindex G h).obj P) ≫ projection G h P)
  rw [reindexComp_inv_projection] at e
  exact (congrArg (fun v => ((reindexComp G f (g ≫ h)).inv.app P).iso.hom.left ≫ v)
    e).trans (reindexComp_inv_projection G f (g ≫ h) P)

lemma reindex_left_unitality (f : X ⟶ Y) :
    (reindexComp G f (𝟙 Y)).inv ≫
      Functor.whiskerRight (reindexId G Y).hom (reindex G f) ≫ (Functor.leftUnitor _).hom =
      eqToHom (congrArg (reindex G) (Category.comp_id f)) := by
  apply NatTrans.ext
  funext P
  apply hom_ext_projection G f
  rw [eqToHom_projection _ _ _ (Category.comp_id f)]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    comp_left, id_left, Category.assoc]
  have e := reindex_map_projection G f (Q := P) ((reindexId G Y).hom.app P)
  rw [reindexId_hom_left] at e
  have d := Category.id_comp (projection G f P)
  rw [d]
  exact (congrArg (fun v => ((reindexComp G f (𝟙 Y)).inv.app P).iso.hom.left ≫ v)
    e).trans (reindexComp_inv_projection G f (𝟙 Y) P)

lemma reindex_right_unitality (f : X ⟶ Y) :
    (reindexComp G (𝟙 X) f).inv ≫
      Functor.whiskerLeft (reindex G f) (reindexId G X).hom ≫ (Functor.rightUnitor _).hom =
      eqToHom (congrArg (reindex G) (Category.id_comp f)) := by
  apply NatTrans.ext
  funext P
  apply hom_ext_projection G f
  rw [eqToHom_projection _ _ _ (Category.id_comp f)]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    comp_left, id_left, Category.assoc, reindexId_hom_left]
  exact reindexComp_inv_projection G (𝟙 X) f P

/-- The actual groupoids of torsors with their coherent restrictions. -/
def pseudofunctor : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Fiber G X.unop))
    (fun f => (reindex G f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (reindexId G X.unop))
    (fun f g => Cat.Hom.isoMk (reindexComp G g.unop f.unop).symm)
    (fun f g h => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_associativity G h.unop g.unop f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_left_unitality G f.unop)
    (fun f => by
      apply Cat.Hom₂.ext
      rw [Cat.Hom₂.eqToHom_toNatTrans]
      exact reindex_right_unitality G f.unop)

/-- Use the morphism universe of the big-site atlas constructions. -/
def classifying : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
  Langlands.CategoryTheory.PseudofunctorHomLift.homLift.{u + 1} (pseudofunctor G)

instance classifying_isGroupoid (X : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((classifying G).obj X) := by
  change IsGroupoid (ULiftHom.{u+1} (Fiber G X.as.unop))
  exact isGroupoid_of_reflects_iso (ULiftHom.equiv (C := Fiber G X.as.unop)).inverse

/-- Effective fppf descent of scheme torsors under affine group schemes. -/
def ClassifyingStackStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom],
    (classifying G).IsStack (Scheme.fppfTopology.over S)

end Langlands.GroupScheme.FppfTorsor
