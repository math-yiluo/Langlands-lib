import Langlands.AlgebraicGeometry.Stacks.PointFiberRepresentability
import Langlands.AlgebraicGeometry.SquareZeroLiftingSmooth
import Langlands.CategoryTheory.Sites.PseudofunctorPointFiberIdentity

/-! # Lifting maps to scheme presentations and their point fibres -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.CategoryTheory.PseudofunctorPointFiber

namespace Langlands.Ngo.Hitchin.PresentationFiber

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B : Scheme.{u}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U T S S₀ : Over B} {ξ : F.obj (.mk (op U))} {η : F.obj (.mk (op T))}
  {V : Over T.left}

/-- The representation on the iterated slice, keeping the base arrows over `B`. -/
def rep (d : (AlgebraicSpace.schemeYoneda T.left).obj V ≅ pointFiberPresheaf F ξ η) :
    (presheaf F ξ η).RepresentableBy (T.iteratedSliceBackward.obj V) :=
  Functor.RepresentableBy.ofEquivalence T.iteratedSliceEquiv.symm
    ((Functor.RepresentableBy.equivUliftYonedaIso _ V).symm d)

/-- Factor the first projection of a point through the scheme representing the fibre. -/
lemma factor (d : (AlgebraicSpace.schemeYoneda T.left).obj V ≅ pointFiberPresheaf F ξ η)
    (a : S ⟶ U) (b : S ⟶ T)
    (e : (F.map a.op.toLoc).toFunctor.obj ξ ≅ (F.map b.op.toLoc).toFunctor.obj η) :
    ∃ (g : S ⟶ (T.iteratedSliceBackward.obj V).left)
      (p : (T.iteratedSliceBackward.obj V).left ⟶ U), g ≫ p = a := by
  let r := rep d
  let P := T.iteratedSliceBackward.obj V
  let x : Points F ξ η (Over.mk b) := ⟨a, e⟩
  let f : Over.mk b ⟶ P := r.homEquiv.symm x
  refine ⟨f.left, (r.homEquiv (𝟙 P)).1, ?_⟩
  have h : r.homEquiv (f ≫ 𝟙 P) = x := by rw [Category.comp_id]; exact r.homEquiv.apply_symm_apply x
  rw [r.homEquiv_comp] at h
  exact congrArg (fun z : Points F ξ η (Over.mk b) => z.1) h

/-- The comparison from restriction by a composite to iterated restriction. -/
abbrev compIso (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
    (q : S₀ ⟶ S) (a : S ⟶ U) (a₀ : S₀ ⟶ U) (h : q ≫ a = a₀)
    (ξ : F.obj (.mk (op U))) :=
  (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc q.op.toLoc a₀.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).app ξ

/-- Lift both the chart map and its identifying isomorphism over `q`. -/
def Lifts (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
    (ξ : F.obj (.mk (op U))) (q : S₀ ⟶ S) (R : F.obj (.mk (op S))) : Prop :=
  ∀ (a₀ : S₀ ⟶ U) (e₀ : (F.map a₀.op.toLoc).toFunctor.obj ξ ≅
      (F.map q.op.toLoc).toFunctor.obj R),
    ∃ (a : S ⟶ U) (h : q ≫ a = a₀) (e : (F.map a.op.toLoc).toFunctor.obj ξ ≅ R),
      compIso F q a a₀ h ξ ≪≫ (F.map q.op.toLoc).toFunctor.mapIso e = e₀

/-- Inclusion of the spectrum of a quotient, with the induced base map. -/
abbrev quotientMap {C : CommRingCat.{u}} (s : Spec C ⟶ B) (I : Ideal C) :
    Over.mk (X := B) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s) ⟶
      Over.mk s :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) rfl

lemma lifts_of_presentation (hξ : IsSmoothSurjectivePresentation F ξ)
    {C : CommRingCat.{u}} (s : Spec C ⟶ B) (I : Ideal C) (hI : I ^ 2 = ⊥)
    (R : F.obj (.mk (op (Over.mk s)))) : Lifts F ξ (quotientMap s I) R := by
  intro a₀ e₀
  let D : Over B := Over.mk s
  let q := quotientMap s I
  obtain ⟨W, ⟨d⟩, hs, _⟩ := hξ D R
  let r := rep d
  let x₀ : Points F ξ R (Over.mk q) := ⟨a₀, e₀⟩
  let f₀ : Over.mk q ⟶ D.iteratedSliceBackward.obj W := r.homEquiv.symm x₀
  have h₀ : f₀.left.left ≫ W.hom = q.left := congrArg CommaMorphism.left (Over.w f₀)
  obtain ⟨g, hg, hg₀⟩ := HasAffineSquareZeroLifting.of_smooth W.hom C I hI f₀.left.left
    (𝟙 D.left) (h₀.trans (Category.comp_id _).symm)
  let f : Over.mk (𝟙 D) ⟶ D.iteratedSliceBackward.obj W :=
    Over.homMk (Over.homMk g (by
      change g ≫ W.hom ≫ D.hom = D.hom
      rw [← Category.assoc, hg]
      exact Category.id_comp D.hom)) (Over.OverMorphism.ext hg)
  let m : Over.mk q ⟶ Over.mk (𝟙 D) := Over.homMk q (Category.comp_id q)
  have hm : m ≫ f = f₀ := Over.OverMorphism.ext (Over.OverMorphism.ext hg₀)
  have h : restrict F ξ R m (r.homEquiv f) = x₀ := by
    change (presheaf F ξ R).map m.op (r.homEquiv f) = x₀
    rw [← r.homEquiv_comp, hm]
    exact r.homEquiv.apply_symm_apply x₀
  let x : Points F ξ R (Over.mk (𝟙 D)) := r.homEquiv f
  let a := x.1
  let c := x.2
  change restrict F ξ R m ⟨a, c⟩ = x₀ at h
  let e := c ≪≫ (Cat.Hom.toNatIso (F.mapId (.mk (op D)))).app R
  have hc : identityPoint F ξ R a e = (⟨a, c⟩ : Points F ξ R (Over.mk (𝟙 D))) := by
    simp [identityPoint, e, D]
  rw [← hc] at h
  have ha : q ≫ a = a₀ := congrArg (fun z : Points F ξ R (Over.mk q) => z.1) h
  refine ⟨a, ha, e, ?_⟩
  have he := (identityPoint_restrict F ξ R q a a₀ ha e).symm.trans h
  exact eq_of_heq (Sigma.mk.inj he).2

private lemma restrict_surjective (q : S₀ ⟶ S) (b : S ⟶ T)
    (hl : Lifts F ξ q ((F.map b.op.toLoc).toFunctor.obj η)) :
    Function.Surjective (restrict F ξ η
      (show Over.mk (q ≫ b) ⟶ Over.mk b from Over.homMk q rfl)) := by
  rintro ⟨a₀, e₀⟩
  let c := compIso F q b (q ≫ b) rfl η
  obtain ⟨a, ha, e, he⟩ := hl a₀ (e₀ ≪≫ c)
  subst a₀
  refine ⟨⟨a, e⟩, ?_⟩
  change (⟨q ≫ a, compIso F q a (q ≫ a) rfl ξ ≪≫
    (F.map q.op.toLoc).toFunctor.mapIso e ≪≫ c.symm⟩ : Points F ξ η (Over.mk (q ≫ b))) = _
  rw [← Iso.trans_assoc, he, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Test the lifting property of a representing scheme on the parameter scheme
of each square-zero diagram, with the given test family pulled back there. -/
lemma smooth_of_lifts (d : (AlgebraicSpace.schemeYoneda T.left).obj V ≅ pointFiberPresheaf F ξ η)
    [LocallyOfFinitePresentation V.hom]
    (hl : ∀ (C : CommRingCat.{u}) (I : Ideal C), I ^ 2 = ⊥ →
      ∀ (s : Spec C ⟶ B) (R : F.obj (.mk (op (Over.mk s)))), Lifts F ξ (quotientMap s I) R) :
    Smooth V.hom := by
  apply HasAffineSquareZeroLifting.smooth
  intro C I hI x₀ y hxy
  let D : Over B := Over.mk (y ≫ T.hom)
  let b : D ⟶ T := Over.homMk y rfl
  let q := quotientMap (y ≫ T.hom) I
  let m : Over.mk (q ≫ b) ⟶ Over.mk b := Over.homMk q rfl
  let f₀ : Over.mk (q ≫ b) ⟶ T.iteratedSliceBackward.obj V :=
    Over.homMk (Over.homMk x₀ (by
      change x₀ ≫ V.hom ≫ T.hom = q.left ≫ y ≫ T.hom
      rw [← Category.assoc, hxy, Category.assoc]
      rfl)) (Over.OverMorphism.ext hxy)
  let r := rep d
  obtain ⟨z, hz⟩ := restrict_surjective (F := F) (ξ := ξ) (η := η) q b
    (hl C I hI _ _) (r.homEquiv f₀)
  let f : Over.mk b ⟶ T.iteratedSliceBackward.obj V := r.homEquiv.symm z
  have hf : m ≫ f = f₀ := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, show r.homEquiv f = z from r.homEquiv.apply_symm_apply z]
    exact hz
  exact ⟨f.left.left, congrArg CommaMorphism.left (Over.w f),
    congrArg CommaMorphism.left (congrArg CommaMorphism.left hf)⟩

end Langlands.Ngo.Hitchin.PresentationFiber
