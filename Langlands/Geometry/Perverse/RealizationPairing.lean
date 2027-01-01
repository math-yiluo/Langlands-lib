import Langlands.Geometry.Perverse.WeilTensorProof
import Langlands.Geometry.Perverse.ExternalDuality
import Langlands.Correspondence.Laumon.WeilRealizationFullyFaithfulProof
import Langlands.Correspondence.Laumon.LisseTensorPowerDescent
import Langlands.Correspondence.Laumon.WeilRealizationOperations

/-! # Duality pairings restricted to the image of Weil realization -/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon MonoidalClosed
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

section

variable {C B D E : Type*} [Category.{v} C] [Category.{v} B] [Category.{v} D] [Category.{v} E]

private def fullYoneda (F : C ⥤ D) [F.Full] [F.Faithful] (P : C) :
    yoneda.obj P ≅ F.op ⋙ yoneda.obj (F.obj P) :=
  Functor.representableByEquiv
    { homEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
      homEquiv_comp := fun f g ↦ F.map_comp f g }

/-- Restriction of a representing isomorphism along a fully faithful functor. -/
private def restrictPairing {A : C ⥤ B} {A' : D ⥤ E} {R : C ⥤ D} {S : B ⥤ E}
    [S.Full] [S.Faithful] {P : B} {Q : E} {Y : D}
    (e : A ⋙ S ≅ R ⋙ A') (p : S.obj P ≅ Q)
    (h : yoneda.obj Y ≅ A'.op ⋙ yoneda.obj Q) :
    A.op ⋙ yoneda.obj P ≅ R.op ⋙ yoneda.obj Y :=
  Functor.isoWhiskerLeft A.op (fullYoneda S P) ≪≫
    Functor.isoWhiskerLeft (A ⋙ S).op (yoneda.mapIso p) ≪≫
    Functor.isoWhiskerRight (NatIso.op e.symm) (yoneda.obj Q) ≪≫
    Functor.isoWhiskerLeft R.op h.symm

private def compareRepresentatives (R : C ⥤ D) [R.Full] [R.Faithful] {X : C} {Y : D}
    (e : yoneda.obj X ≅ R.op ⋙ yoneda.obj Y) (hy : R.essImage Y) : R.obj X ≅ Y :=
  R.mapIso (Yoneda.fullyFaithful.preimageIso
    (e ≪≫ Functor.isoWhiskerLeft R.op (yoneda.mapIso hy.getIso.symm) ≪≫
      (fullYoneda R hy.witness).symm)) ≪≫ hy.getIso

end

attribute [local instance 30000] adicDerived
attribute [local instance] boundedConstructibleBraiding

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

section

open ProEtaleWeilSheaf

variable {U : Scheme.{u}} [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]

local instance (priority := 20000) : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ U) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

abbrev nativeRight (M : WeilComplex k ℓ U) :=
  Prod.sectL _ M ⋙ WeilComplex.nativeConstructibleTensor k ℓ U

set_option maxHeartbeats 1400000 in
private def weilPairing (M N : WeilComplex k ℓ U) :
    yoneda.obj (weilHom M N) ≅ (nativeRight M).op ⋙ yoneda.obj N := by
  let C := nativeDerivedClosedComparison k ℓ U
  let := C.weilClosed.monoidal
  let I := (WeilComplex.objectProperty k ℓ U).ι
  let e : nativeRight M ⋙ I ≅ I ⋙ tensorRight M.obj :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      change (f.hom ⊗ₘ 𝟙 M.obj) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ▷ M.obj)
      rw [tensorHom_id, Category.id_comp, Category.comp_id])
  let a := (C.weilClosed.adjunction M.obj).compYonedaIso.app N.obj
  let b := (C.homModels.nativeModel N.obj).app (op M.obj)
  exact fullYoneda I (weilHom M N) ≪≫ Functor.isoWhiskerLeft I.op (yoneda.mapIso b.symm) ≪≫
    (restrictPairing (R := I) (S := I) e (Iso.refl (I.obj N)) a).symm

set_option maxHeartbeats 1400000 in
private def weilDualPairing (M : WeilComplex k ℓ U) :
    yoneda.obj (weilDual M) ≅
      (nativeRight M ⋙ WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k))).op ⋙
        yoneda.obj (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ (Spec (.of k)))) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (U ↘ Spec (.of k))
  let adj := WeilComplex.derivedLowerShriekUpperShriekAdjunction (k₀ := k) (l := ℓ)
    (U ↘ Spec (.of k))
  exact weilPairing M (WeilComplex.dualizingComplex k ℓ U) ≪≫
    Functor.isoWhiskerLeft (nativeRight M).op
      (adj.compYonedaIso.app (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ (Spec (.of k)))))

end

set_option maxHeartbeats 1000000 in
private def realizationUnit (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] : (weilRealization k ℓ (point k)).obj (𝟙_ _) ≅
      WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ (Spec (.of k))) := by
  let Z := point k
  let L : ProEtale.LisseSheaf ℓ Z.left := ProEtale.LisseSheaf.unit ℓ
  let e : lisseComplex ℓ Z.left L ≅ 𝟙_ _ := ObjectProperty.isoMk _
    ((DerivedCategory.singleFunctor _ 0).mapIso (ProEtale.adicSheafEquivCondensedModTensorUnitIso
      ℓ Z.left) ≪≫ DerivedCategory.singleFunctorObjUnitIso _)
  let b : lisseWeilSheaf (k := k) L ≅ WeilSheaf.adicConstant k ℓ Z.left :=
    ObjectProperty.isoMk _ (ProEtaleWeilSheaf.geometricFiberPullbackUnitIso k ℓ Z.left)
  exact (weilRealization k ℓ Z).mapIso e.symm ≪≫ lisseWeilSheafComplexIso Z L ≪≫
    WeilSheaf.toComplex.mapIso b

section

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

/-- Compatibility with the tensor functor in the first variable. -/
def RealizesTensorRight (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (K : Db ℓ X.left) : Prop :=
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let R := weilRealization k ℓ X
  Nonempty (tensorRight K ⋙ R ≅ R ⋙ nativeRight (R.obj K))

variable [Fact (ringChar k).Prime]

private abbrev projectionToPoint (X : Over (Spec (.of k))) : X ⟶ point k :=
  Over.homMk X.hom (Category.comp_id _)

set_option maxHeartbeats 1500000 in
private def arithmeticPairing (K : Db ℓ X.left) :
    yoneda.obj (verdierDual ℓ (X := X) K) ≅
      (tensorRight K ⋙ boundedConstructibleLowerShriek ℓ (projectionToPoint X)).op ⋙
        yoneda.obj (𝟙_ _) := by
  rw [toPoint_ext (projectionToPoint X) (toPoint X)]
  let cK : Closed K := ⟨_, boundedConstructibleTensorIhomAdjunction (X := X) K⟩
  let a := (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)
  let b := boundedConstructibleUpperShriekAdjunction ℓ (toPoint X)
  exact (a.comp b).compYonedaIso.app (𝟙_ _)

set_option maxHeartbeats 2000000 in
/-- The arithmetic Verdier dual represents the restriction of the Weil dual's
Yoneda presheaf to arithmetic complexes. -/
lemma dualYoneda (K : Db ℓ X.left) (h : RealizesTensorRight X K) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let R := weilRealization k ℓ X
    Nonempty (yoneda.obj (verdierDual ℓ (X := X) K) ≅ R.op ⋙ yoneda.obj (weilDual (R.obj K))) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let f := projectionToPoint X
  have : IsSeparated f.left := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType f.left := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact f.left := ‹QuasiCompact X.hom›
  have : (X.left ↘ Spec (.of k)).IsOver (Spec (.of k)) := ⟨Category.comp_id _⟩
  have : LocallyOfFiniteType ((point k).left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (point k).hom)
  have : QuasiCompact ((point k).left ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (point k).hom)
  have : IsSeparated ((point k).left ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (point k).hom)
  let R := weilRealization k ℓ X
  let S := weilRealization k ℓ (point k)
  have hS : S.Full ∧ S.Faithful := weilRealizationFullyFaithful k ℓ (point k)
  obtain ⟨_, _⟩ := hS
  obtain ⟨t⟩ := h
  let e : (tensorRight K ⋙ boundedConstructibleLowerShriek ℓ f) ⋙ S ≅
      R ⋙ nativeRight (R.obj K) ⋙ WeilComplex.derivedLowerShriek k ℓ (X.left ↘ Spec (.of k)) :=
    Functor.isoWhiskerLeft (tensorRight K)
      (weilRealizationLowerShriekIso ℓ f (compactificationOverField f)) ≪≫
      Functor.isoWhiskerRight t (WeilComplex.derivedLowerShriek k ℓ f.left)
  exact ⟨arithmeticPairing K ≪≫
    restrictPairing (R := R) (S := S) e (realizationUnit k ℓ) (weilDualPairing (R.obj K))⟩

set_option maxHeartbeats 1500000 in
/-- Once the dual belongs to the essential image, this representability
comparison identifies its arithmetic model. -/
lemma dualRealizationOfImage (K : Db ℓ X.left) (h : RealizesTensorRight X K) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let R := weilRealization k ℓ X
    R.essImage (weilDual (R.obj K)) →
      Nonempty (R.obj (verdierDual ℓ (X := X) K) ≅ weilDual (R.obj K)) := by
  intro R hy
  obtain ⟨e⟩ := dualYoneda (X := X) K h
  obtain ⟨_, _⟩ := weilRealizationFullyFaithful k ℓ X
  exact ⟨compareRepresentatives (weilRealization k ℓ X) e hy⟩

end

end Langlands.Geometry.Perverse.WeightAmplification
