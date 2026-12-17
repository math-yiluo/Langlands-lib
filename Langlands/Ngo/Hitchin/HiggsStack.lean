import Langlands.Ngo.Hitchin.Higgs
import Langlands.Ngo.Hitchin.BunStack
import Langlands.GroupScheme.TorsorQuotientStackProof
import Langlands.AlgebraicGeometry.Stacks.CoarseSpace

/-! # The stack of Higgs pairs and its characteristic morphism -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

namespace HiggsPair

variable {Y : Scheme.{u}} (G : GroupScheme Y) (V : Over Y) [ModObj G.X V]

/-- Express a field on a bundle as the target map in the quotient groupoid. -/
def quotientEquivalence : HiggsPair G V ≌ FppfTorsor.QuotientObject G V where
  functor := {
    obj P := ⟨P.bundle, P.fieldMap⟩
    map f := ⟨f.bundleMap, f.comm⟩ }
  inverse := {
    obj P := ⟨P.P, P.a⟩
    map f := ⟨f.e, f.comm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end HiggsPair

open scoped HiggsPair
open FppfTorsor.QuotientObject

variable {B : Scheme.{u}} (X : Over B) (G : GroupScheme X.left)
  (V : Over X.left) [ModObj G.X V]

/-- The groupoids of pairs on the curve family with coherent restriction. -/
abbrev higgsStack : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
  Langlands.CategoryTheory.StackPullback.reindex (Over.pullback X.hom) (quotient G V)

instance higgsStack_isGroupoid (S : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((higgsStack X G V).obj S) := by
  change IsGroupoid (ULiftHom.{u+1} (Fiber G V (family X S.as.unop)))
  exact isGroupoid_of_reflects_iso (ULiftHom.equiv (C := Fiber G V (family X S.as.unop))).inverse

/-- Identify each fibre with the groupoid of Higgs pairs. -/
def higgsStackEquivalence (S : Over B) :
    Higgs X G V S ≌ (higgsStack X G V).obj (.mk (op S)) :=
  (HiggsPair.quotientEquivalence (familyGroup X G S)
    ((Over.pullback (family X S).hom).obj V)).trans ULiftHom.equiv

/-- Fppf descent for pairs with affine structure group. -/
theorem higgsStack_isStack [IsAffineHom G.X.hom] :
    (higgsStack X G V).IsStack (Scheme.fppfTopology.over B) := by
  let := FppfTorsor.quotientStackStatement G V
  exact Langlands.CategoryTheory.StackPullback.isStack_reindex
    (Over.pullback X.hom) (quotient G V) _ _
    (Scheme.fppfTopology.coverPreserving_overPullback X.hom)

variable {S T : Over B}

/-- Restrict pairs along a change of parameter scheme. -/
def Higgs.restrict (f : S ⟶ T) : Higgs X G V T ⥤ Higgs X G V S :=
  (higgsStackEquivalence X G V T).functor ⋙
    ((higgsStack X G V).map f.op.toLoc).toFunctor ⋙ (higgsStackEquivalence X G V S).inverse

theorem Higgs.restrict_bundle (f : S ⟶ T) (P : Higgs X G V T) :
    ((Higgs.restrict X G V f).obj P).bundle = (Bun.restrict X G f).obj P.bundle := rfl

variable {G V} {C : Over X.left} (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

@[reassoc]
theorem characteristicParameter_fac (P : Higgs X G V S) :
    P.bundle.X.hom ≫ (characteristicParameter X χ h P).left =
      P.fieldMap.hom.left ≫ pullback.fst V.hom (family X S).hom ≫ χ.left := by
  change P.bundle.X.hom ≫ P.characteristic ((Over.pullback (family X S).hom).map χ)
    (h.pullback χ (family X S).hom) ≫ pullback.fst C.hom (family X S).hom = _
  rw [← Category.assoc, HiggsPair.characteristic_fac, Over.comp_left, Category.assoc]
  simp

theorem characteristicParameter_restrict (f : S ⟶ T) (P : Higgs X G V T) :
    characteristicParameter X χ h ((Higgs.restrict X G V f).obj P) =
      (Over.pullback X.hom).map f ≫ characteristicParameter X χ h P := by
  apply Over.OverMorphism.ext
  let g := (Over.pullback X.hom).map f
  let Q := (HiggsPair.quotientEquivalence _ _).functor.obj P
  rw [← cancel_epi ((Higgs.restrict X G V f).obj P).bundle.X.hom,
    characteristicParameter_fac, Over.comp_left]
  change (restrict G V g Q).a.hom.left ≫ pullback.fst V.hom (family X S).hom ≫ χ.left =
    pullback.snd P.bundle.X.hom g.left ≫ g.left ≫ (characteristicParameter X χ h P).left
  rw [restrict_fst_assoc, ← Category.assoc (pullback.snd _ _), ← pullback.condition,
    Category.assoc, characteristicParameter_fac]
  rfl

private def characteristicOnClasses (S : Over B) :
    (isoClasses (higgsStack X G V)).obj (op S) → (base X C).obj (op S) :=
  Quotient.lift (s := isIsomorphicSetoid ((higgsStack X G V).obj (.mk (op S))))
    (fun P => (parameterEquiv X C S).symm
      (characteristicParameter X χ h ((higgsStackEquivalence X G V S).inverse.obj P))) (by
      intro P Q e
      obtain ⟨i⟩ := e
      exact congrArg (parameterEquiv X C S).symm (characteristicParameter_eq X χ h
        ((higgsStackEquivalence X G V S).inverse.map i.hom)))

private theorem characteristicOnClasses_map (f : S ⟶ T)
    (x : (isoClasses (higgsStack X G V)).obj (op T)) :
    characteristicOnClasses X χ h S ((isoClasses (higgsStack X G V)).map f.op x) =
      (base X C).map f.op (characteristicOnClasses X χ h T x) := by
  refine Quotient.inductionOn x fun P => ?_
  apply (parameterEquiv X C S).injective
  exact characteristicParameter_restrict X χ h f
    ((higgsStackEquivalence X G V T).inverse.obj P)

private def presheafMap (F H : (Over B)ᵒᵖ ⥤ Type (u+1))
    (a : ∀ S : Over B, F.obj (op S) → H.obj (op S))
    (ha : ∀ {S T : Over B} (f : S ⟶ T) (x : F.obj (op T)),
      a S (F.map f.op x) = H.map f.op (a T x)) : F ⟶ H where
  app S := ↾(a S.unop)
  naturality {S T} f := by
    apply ConcreteCategory.hom_ext
    exact ha f.unop

/-- The characteristic section as a morphism to the presheaf of sections. -/
def characteristicMap : isoClasses (higgsStack X G V) ⟶ base X C :=
  presheafMap (isoClasses (higgsStack X G V)) (base X C)
    (characteristicOnClasses X χ h) (characteristicOnClasses_map X χ h)

theorem characteristicMap_class (P : Higgs X G V S) :
    parameterEquiv X C S ((characteristicMap X χ h).app (op S)
      (classOf (F := higgsStack X G V) ((higgsStackEquivalence X G V S).functor.obj P))) =
        characteristicParameter X χ h P := rfl

end Langlands.Ngo.Hitchin
