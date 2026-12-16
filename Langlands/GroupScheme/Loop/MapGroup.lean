import Langlands.GroupScheme.TorsorExtension
import Langlands.GroupScheme.Loop.CosetMap

/-! # Changing group in the framed description of the affine Grassmannian -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
  {H G K : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

namespace Framed

/-- A change of group carrying the first punctured section to the second. -/
def Extends (φ : H ⟶ G) (x : Framed H A) (y : Framed G A) : Prop :=
  ∃ i : Along ((baseChange (discSpec A).hom).map φ) x.P y.P, x.frame ≫ i.hom = y.frame

variable {φ : H ⟶ G} {ψ : G ⟶ K}
  {x x' : Framed H A} {y y' : Framed G A} {z : Framed K A}

theorem Extends.refl (x : Framed H A) : Extends (𝟙 H) x x := by
  unfold Extends
  rw [(baseChange (discSpec A).hom).map_id]
  exact ⟨Along.id x.P, Category.comp_id _⟩

theorem Extends.trans (h : Extends φ x y) (e : Extends ψ y z) :
    Extends (φ ≫ ψ) x z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := e
  unfold Extends
  rw [Functor.map_comp]
  refine ⟨i.comp j, ?_⟩
  change x.frame ≫ i.hom ≫ j.hom = z.frame
  rw [← Category.assoc, hi, hj]

private theorem comparison {S T U : Scheme.{u}} (a : T ⟶ S) (b : U ⟶ T)
    (c : U ⟶ S) (h : b ≫ a = c) {H G : GroupScheme S} (φ : H ⟶ G) :
    (Descent.pullbackComparison a b c h H).inv ≫ (baseChange b).map ((baseChange a).map φ) =
      (baseChange c).map φ ≫ (Descent.pullbackComparison a b c h G).inv := by
  apply (cancel_mono (Descent.pullbackComparison a b c h G).hom).mp
  rw [Category.assoc, Descent.pullbackComparison_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem carry_frame {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {x : Framed H A} {y : Framed G A} (f : A ⟶ B) (i : x.P.X ⟶ y.P.X)
    (h : x.frame ≫ i = y.frame) :
    (x.map f).frame ≫ (Over.pullback (discSpecMap f).left).map i = (y.map f).frame := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hm : ((Over.pullback (discSpecMap f).left).map i).left ≫
        pullback.fst y.P.X.hom (discSpecMap f).left =
        pullback.fst x.P.X.hom (discSpecMap f).left ≫ i.left :=
      pullback.lift_fst _ _ _
    have he : x.frame.left ≫ i.left = y.frame.left := congrArg (fun u => u.left) h
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => (x.map f).frame.left ≫ z) hm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun z => z ≫ i.left) (map_frame_fst f x)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (fun z => (puncturedSpecMap f).left ≫ z) he).trans (map_frame_fst f y).symm
  · exact (Over.w _).trans (Over.w (y.map f).frame).symm

theorem Extends.map (h : Extends φ x y) (f : A ⟶ B) :
    Extends φ (x.map f) (y.map f) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨(i.pullback (discSpecMap f).left).changeGroup _ _ _
    (comparison _ _ _ (Over.w (discSpecMap f)) φ), carry_frame f i.hom hi⟩

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

theorem Extends.rel (h : Extends φ x y) (h' : Extends φ x' y') (e : x.Rel x') :
    y.Rel y' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  obtain ⟨u, hu⟩ := e
  obtain ⟨a, ha⟩ := i.compare j u
  refine ⟨a, ?_⟩
  rw [← hi, Category.assoc, ha, ← Category.assoc, hu, hj]

private theorem affine_discGroup (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (A : CommAlgCat.{u} k) : IsAffineHom (discGroup G A).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (discSpec A).hom)
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)

variable [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]

theorem extends_exists (ht : TwistedTorsorStatement.{u}) (φ : H ⟶ G) (x : Framed H A) :
    ∃ y : Framed G A, Extends φ x y := by
  have : IsAffineHom (discGroup H A).X.hom := affine_discGroup H A
  have : IsAffineHom (discGroup G A).X.hom := affine_discGroup G A
  obtain ⟨Q, ⟨i⟩⟩ := Along.exists_extension ht ((baseChange (discSpec A).hom).map φ) x.P
  exact ⟨⟨Q, x.frame ≫ i.hom⟩, i, rfl⟩

end Framed

variable [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (ht : TwistedTorsorStatement.{u}) (φ : H ⟶ G)

def extendClass (A : CommAlgCat.{u} k) : Grassmannian H A → Grassmannian G A :=
  Quotient.map (fun x => (Framed.extends_exists ht φ x).choose)
    (fun x x' h => (Framed.extends_exists ht φ x).choose_spec.rel
      (Framed.extends_exists ht φ x').choose_spec h)

theorem extendClass_eq {x : Framed H A} {y : Framed G A} (h : Framed.Extends φ x y) :
    extendClass ht φ A (Quotient.mk _ x) = Quotient.mk _ y :=
  Quotient.sound ((Framed.extends_exists ht φ x).choose_spec.rel h (Framed.Rel.refl x))

theorem extendClass_natural (f : A ⟶ B) (z : Grassmannian H A) :
    extendClass ht φ B (mapGrassmannian H f z) =
      mapGrassmannian G f (extendClass ht φ A z) := by
  refine Quotient.inductionOn z ?_
  intro x
  exact extendClass_eq ht φ ((Framed.extends_exists ht φ x).choose_spec.map f)

/-- Change of structure group, given existence of contracted products. -/
def mapGroupOfTwists : grassmannian H ⟶ grassmannian G where
  app A := TypeCat.ofHom (extendClass ht φ A)
  naturality {A B} f := by
    ext x
    exact extendClass_natural ht φ f x

theorem mapGroupOfTwists_id (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    mapGroupOfTwists ht (𝟙 G) = 𝟙 (grassmannian G) := by
  ext A z
  refine Quotient.inductionOn z ?_
  intro x
  exact extendClass_eq ht _ (Framed.Extends.refl x)

theorem mapGroupOfTwists_comp [IsAffineHom K.X.hom] [Flat K.X.hom]
    [LocallyOfFinitePresentation K.X.hom] (ψ : G ⟶ K) :
    mapGroupOfTwists ht (φ ≫ ψ) = mapGroupOfTwists ht φ ≫ mapGroupOfTwists ht ψ := by
  ext A z
  refine Quotient.inductionOn z ?_
  intro x
  let y := (Framed.extends_exists ht φ x).choose
  exact extendClass_eq ht _ ((Framed.extends_exists ht φ x).choose_spec.trans
    (Framed.extends_exists ht ψ y).choose_spec)

private theorem sections_map {S : Scheme.{u}} {H G : GroupScheme S} (φ : H ⟶ G)
    {D Z : Over S} (j : Z ⟶ D) (g : Z ⟶ H.X) :
    (sectionsEquiv H j).symm g ≫ ((baseChange D.hom).map φ).hom.hom =
      (sectionsEquiv G j).symm (g ≫ φ.hom.hom) := by
  apply (sectionsEquiv G j).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  have h : ((baseChange D.hom).map φ).hom.hom.left ≫ pullback.fst G.X.hom D.hom =
      pullback.fst H.X.hom D.hom ≫ φ.hom.hom.left := pullback.lift_fst _ _ _
  refine (sectionsEquiv_left G j _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun u => ((sectionsEquiv H j).symm g).left ≫ u) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun u => u ≫ φ.hom.hom.left) (sectionsEquiv_symm_fst H j g)

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

private def alongRegular {S : Scheme.{u}} {H G : GroupScheme S}
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (φ : H ⟶ G) :
    Along φ (trivial H) (trivial G) where
  hom := φ.hom.hom
  equivariant h p := MonObj.mul_comp h p φ.hom.hom

theorem extendClass_ofLoop (g : puncturedSpec A ⟶ H.X) :
    extendClass ht φ A (Quotient.mk _ (ofLoop H (A := A) g)) =
      Quotient.mk _ (ofLoop G (A := A) (g ≫ φ.hom.hom)) := by
  apply extendClass_eq
  exact ⟨alongRegular ((baseChange (discSpec A).hom).map φ), sections_map φ (puncture A) g⟩

end Langlands.GroupScheme.Loop
