import Langlands.GroupScheme.Loop.Grassmannian
import Langlands.GroupScheme.SmoothNormalizer.BaseChange

/-! # The Grassmannian under restriction of the coefficient field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Loop

namespace GrassmannianRestrict

variable {K L : Type u} [CommRing K] [CommRing L] (σ : K →+* L)
  (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))

/-- Restriction of scalars from `L`-algebras to `K`-algebras along `σ`. -/
abbrev resσ : CommAlgCat.{u} (CommRingCat.of L) ⥤ CommAlgCat.{u} (CommRingCat.of K) :=
  letI := σ.toAlgebra
  SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of K) L)

/-- The map of discs `Spec L[[t]] → Spec K[[t]]` given by `σ` on coefficients. -/
abbrev discBase : Spec (CommRingCat.of (PowerSeries L)) ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.map σ))

/-- The base change of `G` along `discBase σ`. -/
abbrev baseGroup : GroupScheme (Spec (CommRingCat.of (PowerSeries L))) :=
  (baseChange (discBase σ)).obj G

theorem discSpec_hom (A : CommAlgCat.{u} (CommRingCat.of L)) :
    (discSpec (k := CommRingCat.of L) A).hom ≫ discBase σ =
      (discSpec (k := CommRingCat.of K) ((resσ σ).obj A)).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

/-- The disc group of `baseGroup σ G` over `A` is the disc group of `G` over `A`, viewed as a
`K`-algebra. -/
abbrev groupIso (A : CommAlgCat.{u} (CommRingCat.of L)) :
    discGroup (baseGroup σ G) A ≅ discGroup G ((resσ σ).obj A) :=
  Descent.pullbackComparison (discBase σ) (discSpec A).hom
    (discSpec (k := CommRingCat.of K) ((resσ σ).obj A)).hom (discSpec_hom σ A) G

variable {σ G}

/-- A framed torsor over `A` as a `K`-algebra gives one under `baseGroup σ G` over `A`. -/
def toFramed {A : CommAlgCat.{u} (CommRingCat.of L)} (x : Framed (k := CommRingCat.of K) G ((resσ σ).obj A)) :
    Framed (k := CommRingCat.of L) (baseGroup σ G) A where
  P := x.P.changeGroup (groupIso σ G A).symm
  frame := x.frame

/-- The inverse construction of `toFramed`. -/
def ofFramed {A : CommAlgCat.{u} (CommRingCat.of L)} (y : Framed (k := CommRingCat.of L) (baseGroup σ G) A) :
    Framed (k := CommRingCat.of K) G ((resσ σ).obj A) where
  P := y.P.changeGroup (groupIso σ G A)
  frame := y.frame

theorem toFramed_rel {A : CommAlgCat.{u} (CommRingCat.of L)}
    {x y : Framed (k := CommRingCat.of K) G ((resσ σ).obj A)} (h : x.Rel y) : (toFramed x).Rel (toFramed y) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.changeGroup _, he⟩

theorem ofFramed_rel {A : CommAlgCat.{u} (CommRingCat.of L)}
    {x y : Framed (k := CommRingCat.of L) (baseGroup σ G) A} (h : x.Rel y) : (ofFramed x).Rel (ofFramed y) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.changeGroup _, he⟩

theorem toFramed_ofFramed {A : CommAlgCat.{u} (CommRingCat.of L)}
    (y : Framed (k := CommRingCat.of L) (baseGroup σ G) A) : (toFramed (ofFramed y)).Rel y :=
  ⟨y.P.changeGroupCancel (groupIso σ G A), Category.comp_id _⟩

theorem ofFramed_toFramed {A : CommAlgCat.{u} (CommRingCat.of L)}
    (x : Framed (k := CommRingCat.of K) G ((resσ σ).obj A)) : (ofFramed (toFramed x)).Rel x :=
  ⟨x.P.changeGroupCancel (groupIso σ G A).symm, Category.comp_id _⟩

section Coherence

variable {S V T U : Scheme.{u}}

omit [CommRing K] [CommRing L] in
/-- Two ways of identifying an iterated base change of a group, in the form needed below. -/
theorem comparison_square (q : V ⟶ S) (f : T ⟶ V) (a : U ⟶ T) (r : U ⟶ V) (b : T ⟶ S)
    (c : U ⟶ S) (hf : a ≫ f = r) (hb : f ≫ q = b) (hc : r ≫ q = c) (ha : a ≫ b = c)
    (H : GroupScheme S) :
    (baseChange a).map (Descent.pullbackComparison q f b hb H).hom ≫
        (Descent.pullbackComparison b a c ha H).hom =
      (Descent.pullbackComparison f a r hf ((baseChange q).obj H)).hom ≫
        (Descent.pullbackComparison q r c hc H).hom := by
  subst hb hc
  exact Descent.pullbackComparison_assoc q a f r hf H

/-- Equal group isomorphisms give isomorphic changes of group. -/
def reindex {H H' : GroupScheme S} (P : FppfTorsor H) {e d : H ≅ H'} (h : e = d) :
    (P.changeGroup e).Hom (P.changeGroup d) where
  iso := Iso.refl _
  equivariant := by subst d; simp

/-- Changing the group before or after a pullback, around a commuting square of group
isomorphisms, gives torsors identified by the identity of the underlying scheme. -/
theorem changeGroup_pullback_square {G₁ G₂ : GroupScheme S} {H₁ H₂ : GroupScheme T}
    (P : FppfTorsor G₂) (f : T ⟶ S) (ι : G₂ ≅ G₁)
    (c₂ : (baseChange f).obj G₂ ≅ H₂) (ι' : H₂ ≅ H₁) (c₁ : (baseChange f).obj G₁ ≅ H₁)
    (h : c₂ ≪≫ ι' = (baseChange f).mapIso ι ≪≫ c₁) :
    ∃ e : (((P.pullback f).changeGroup c₂).changeGroup ι').Hom
        (((P.changeGroup ι).pullback f).changeGroup c₁),
      e.iso.hom.left = 𝟙 _ := by
  let Q := P.pullback f
  let h₁ : (((P.pullback f).changeGroup c₂).changeGroup ι') ⟶ Q.changeGroup (c₂ ≪≫ ι') :=
    Q.changeGroupTrans c₂ ι'
  let h₂ : Q.changeGroup (c₂ ≪≫ ι') ⟶ Q.changeGroup ((baseChange f).mapIso ι ≪≫ c₁) :=
    reindex Q h
  let h₃ : Q.changeGroup ((baseChange f).mapIso ι ≪≫ c₁) ⟶
      (Q.changeGroup ((baseChange f).mapIso ι)).changeGroup c₁ :=
    (Q.changeGroupTrans ((baseChange f).mapIso ι) c₁).symm
  let h₄ : (Q.changeGroup ((baseChange f).mapIso ι)).changeGroup c₁ ⟶
      ((P.changeGroup ι).pullback f).changeGroup c₁ :=
    (P.changeGroupPullback ι f).symm.changeGroup c₁
  refine ⟨h₁ ≫ h₂ ≫ h₃ ≫ h₄, ?_⟩
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]

end Coherence

/-- The comparison of disc groups for a map of coefficient algebras, written with the map of
discs over `K`. -/
abbrev discComparison {A A' : CommAlgCat.{u} (CommRingCat.of L)} (g : A ⟶ A') :
    (baseChange (discSpecMap ((resσ σ).map g)).left).obj (discGroup (baseGroup σ G) A) ≅
      discGroup (baseGroup σ G) A' :=
  Descent.pullbackComparison (discSpec (k := CommRingCat.of L) A).hom
    (discSpecMap ((resσ σ).map g)).left (discSpec (k := CommRingCat.of L) A').hom
    (Over.w (discSpecMap g)) (baseGroup σ G)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem groupIso_naturality {A A' : CommAlgCat.{u} (CommRingCat.of L)} (g : A ⟶ A') :
    Descent.pullbackComparison (discSpec (k := CommRingCat.of K) ((resσ σ).obj A)).hom
        (discSpecMap ((resσ σ).map g)).left
        (discSpec (k := CommRingCat.of K) ((resσ σ).obj A')).hom
        (Over.w (discSpecMap ((resσ σ).map g))) G ≪≫ (groupIso σ G A').symm =
      (baseChange (discSpecMap ((resσ σ).map g)).left).mapIso (groupIso σ G A).symm ≪≫
        discComparison (σ := σ) (G := G) g := by
  have hsq := comparison_square (discBase σ) (discSpec (k := CommRingCat.of L) A).hom
    (discSpecMap ((resσ σ).map g)).left (discSpec (k := CommRingCat.of L) A').hom
    (discSpec (k := CommRingCat.of K) ((resσ σ).obj A)).hom
    (discSpec (k := CommRingCat.of K) ((resσ σ).obj A')).hom
    (Over.w (discSpecMap g)) (discSpec_hom σ A) (discSpec_hom σ A')
    (Over.w (discSpecMap ((resσ σ).map g))) G
  apply Iso.ext
  change _ ≫ (groupIso σ G A').inv = (baseChange _).map (groupIso σ G A).inv ≫ _
  rw [Iso.comp_inv_eq, Category.assoc]
  let dg := (discSpecMap ((resσ σ).map g)).left
  refine Eq.trans ?_ (congrArg (fun z => (baseChange dg).map (groupIso σ G A).inv ≫ z) hsq)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun z => z ≫ _) ((baseChange dg).map_comp _ _))
  refine Eq.trans ?_
    (congrArg (fun z => (baseChange dg).map z ≫ _) (groupIso σ G A).inv_hom_id.symm)
  refine Eq.trans ?_ (congrArg (fun z => z ≫ _) ((baseChange dg).map_id _).symm)
  exact (Category.id_comp _).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toFramed_map_rel {A A' : CommAlgCat.{u} (CommRingCat.of L)} (g : A ⟶ A')
    (x : Framed (k := CommRingCat.of K) G ((resσ σ).obj A)) :
    (toFramed (x.map ((resσ σ).map g))).Rel ((toFramed x).map g) := by
  obtain ⟨e, he⟩ := changeGroup_pullback_square x.P (discSpecMap ((resσ σ).map g)).left
    (groupIso σ G A).symm
    (Descent.pullbackComparison (discSpec (k := CommRingCat.of K) ((resσ σ).obj A)).hom
      (discSpecMap ((resσ σ).map g)).left
      (discSpec (k := CommRingCat.of K) ((resσ σ).obj A')).hom
      (Over.w (discSpecMap ((resσ σ).map g))) G)
    (groupIso σ G A').symm (discComparison (σ := σ) (G := G) g) (groupIso_naturality g)
  refine ⟨e, ?_⟩
  apply Over.OverMorphism.ext
  refine (congrArg (fun z => (toFramed (x.map ((resσ σ).map g))).frame.left ≫ z) he).trans ?_
  exact Category.comp_id _

variable (σ G) in
/-- The comparison of Grassmannians, naturally in the `L`-algebra. -/
def comparison : resσ σ ⋙ grassmannian (k := CommRingCat.of K) G ⟶
    grassmannian (k := CommRingCat.of L) (baseGroup σ G) where
  app A := TypeCat.ofHom (Quotient.map toFramed fun _ _ h => toFramed_rel h)
  naturality A A' g := by
    ext x
    exact Quotient.inductionOn x fun y => Quotient.sound (toFramed_map_rel g y)

theorem comparison_bijective (A : CommAlgCat.{u} (CommRingCat.of L)) :
    Function.Bijective fun x => (comparison σ G).app A x := by
  constructor
  · intro w₁ w₂ h
    induction w₁ using Quotient.inductionOn
    induction w₂ using Quotient.inductionOn
    rename_i x y
    have hxy : (toFramed x).Rel (toFramed y) := Quotient.exact h
    exact Quotient.sound
      (((ofFramed_toFramed x).symm.trans (ofFramed_rel hxy)).trans (ofFramed_toFramed y))
  · intro w
    induction w using Quotient.inductionOn
    rename_i y
    exact ⟨⟦ofFramed y⟧, Quotient.sound (toFramed_ofFramed y)⟩

end GrassmannianRestrict

end Langlands.GroupScheme.Loop
