import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.Loop.PicardFunctor

/-! # Extension of structure group on the local Picard functor -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {J H : GroupScheme S} [IsCommMonObj J.X]
  {φ : J ⟶ H} {P R : FppfTorsor J} {P' R' : FppfTorsor H}

/-- A pair of equivariant maps along the same group homomorphism induces
an equivariant map of contracted products. -/
theorem Along.exists_product (i : Along φ P P') (j : Along φ R R')
    (D : ContractedProduct P R) (E : ContractedProduct P' R') :
    ∃ a : Along φ D.Q E.Q, ∀ {W : Over S} (p : W ⟶ P.X) (r : W ⟶ R.X),
      (lift p r ≫ D.q) ≫ a.hom = lift (p ≫ i.hom) (r ≫ j.hom) ≫ E.q := by
  let b := lift (fst P.X R.X ≫ i.hom) (snd P.X R.X ≫ j.hom) ≫ E.q
  have hb {W : Over S} (p : W ⟶ P.X) (r : W ⟶ R.X) :
      lift p r ≫ b = lift (p ≫ i.hom) (r ≫ j.hom) ≫ E.q := by
    unfold b
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  have hbal {W : Over S} (g : W ⟶ J.X) (p : W ⟶ P.X) (r : W ⟶ R.X) :
      lift (g • p) r ≫ b = lift p (g • r) ≫ b := by
    rw [hb, hb, i.equivariant, j.equivariant, E.balanced]
  obtain ⟨a, ha, _⟩ := D.existsUnique_desc b hbal
  have he {W : Over S} (g : W ⟶ J.X) (z : W ⟶ D.Q.X) :
      (g • z) ≫ a = (g ≫ φ.hom.hom) • (z ≫ a) := by
    apply D.local_lift_ext z
    intro U t p r h
    rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc t z,
      ← h, ← D.smul_left, Category.assoc, Category.assoc (lift p r), ha, hb, hb,
      i.equivariant, E.smul_left, Category.assoc]
  refine ⟨⟨a, he⟩, ?_⟩
  intro W p r
  exact (Category.assoc _ _ a).trans ((congrArg (lift p r ≫ ·) ha).trans (hb p r))

end Langlands.GroupScheme.FppfTorsor

namespace Langlands.GroupScheme.Loop
open FppfTorsor

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X]

omit [IsCommMonObj H.X] in
theorem Framed.Extends.product {φ : J ⟶ H} {x y : Framed J A} {x' y' : Framed H A}
    (hx : x.Extends φ x') (hy : y.Extends φ y')
    (D : ContractedProduct x.P y.P) (E : ContractedProduct x'.P y'.P) :
    (x.product y D).Extends φ (x'.product y' E) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨a, ha⟩ := i.exists_product j D E
  refine ⟨a, ?_⟩
  change (lift x.frame y.frame ≫ D.q) ≫ a.hom = lift x'.frame y'.frame ≫ E.q
  rw [ha, hi, hj]

private theorem affineDisc (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom J.X.hom] (A : CommAlgCat.{u} k) : IsAffineHom (discGroup J A).X.hom := by
  change IsAffineHom (pullback.snd J.X.hom (discSpec A).hom)
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom J.X.hom)

variable [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
  [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (ht : TwistedTorsorStatement.{u}) (φ : J ⟶ H)

theorem extendClass_mul (x y : Grassmannian J A) :
    extendClass ht φ A (Picard.mul ht x y) =
      Picard.mul ht (extendClass ht φ A x) (extendClass ht φ A y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  obtain ⟨x', hx⟩ := Framed.extends_exists ht φ x
  obtain ⟨y', hy⟩ := Framed.extends_exists ht φ y
  have := affineDisc J A
  have := affineDisc H A
  let D := (ContractedProduct.nonempty ht x.P y.P).some
  let E := (ContractedProduct.nonempty ht x'.P y'.P).some
  rw [Picard.mul_mk ht x y D, extendClass_eq ht φ hx, extendClass_eq ht φ hy,
    Picard.mul_mk ht x' y' E, extendClass_eq ht φ (hx.product hy D E)]

variable [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- Extension along a homomorphism of affine commutative groups on the disc
as a natural transformation of commutative group valued functors. -/
def picardExtension : Picard.functorOfTwists ht J ⟶ Picard.functorOfTwists ht H where
  app A := by
    letI := Picard.commGroup ht J A
    letI := Picard.commGroup ht H A
    exact CommGrpCat.ofHom {
      toFun := extendClass ht φ A
      map_one' := by
        change extendClass ht φ A (Picard.unit J A) = Picard.unit H A
        refine (extendClass_ofLoop (A := A) ht φ 1).trans ?_
        exact congrArg (fun g : puncturedSpec A ⟶ H.X =>
          Quotient.mk _ (ofLoop H (A := A) g)) (MonObj.one_comp φ.hom.hom)
      map_mul' := extendClass_mul ht φ }
  naturality {A B} f := by
    ext x
    exact extendClass_natural ht φ f x

theorem picardExtension_forget :
    Functor.whiskerRight (picardExtension ht φ) (forget CommGrpCat) =
      mapGroupOfTwists ht φ := rfl

end Langlands.GroupScheme.Loop
