import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.ArtinSchreierFunctionBaseChange
import Langlands.Correspondence.Laumon.FourierPullback
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Geometry

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

private abbrev constantMap := Spec.map (CommRingCat.ofHom (algebraMap k k₁))

private abbrev lineChange : affineLine k₁ ⟶ affineLine k :=
  fourierLineBaseChange k k₁

private theorem fourierLineBaseChange_over :
    lineChange k k₁ ≫ (affineLine k ↘ Spec (.of k)) =
      (affineLine k₁ ↘ Spec (.of k₁)) ≫ constantMap k k₁ :=
  AffineSpace.map_over _

/-- The change-of-constants map on the product of the affine line and its dual. -/
def fourierPlaneBaseChange : affinePlane k₁ ⟶ affinePlane k :=
  pullback.lift (affinePlane.fst k₁ ≫ lineChange k k₁)
    (affinePlane.snd k₁ ≫ lineChange k k₁) (by
      change (affinePlane.fst k₁ ≫ lineChange k k₁) ≫ (affineLine k ↘ Spec (.of k)) =
        (affinePlane.snd k₁ ≫ lineChange k k₁) ≫ (affineLine k ↘ Spec (.of k))
      simp only [Category.assoc, fourierLineBaseChange_over]
      have h : affinePlane.fst k₁ ≫ (affineLine k₁ ↘ Spec (.of k₁)) =
          affinePlane.snd k₁ ≫ (affineLine k₁ ↘ Spec (.of k₁)) := pullback.condition
      simpa only [Category.assoc] using congrArg (· ≫ constantMap k k₁) h)

@[reassoc]
theorem fourierPlaneBaseChange_fst :
    fourierPlaneBaseChange k k₁ ≫ affinePlane.fst k =
      affinePlane.fst k₁ ≫ lineChange k k₁ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem fourierPlaneBaseChange_snd :
    fourierPlaneBaseChange k k₁ ≫ affinePlane.snd k =
      affinePlane.snd k₁ ≫ lineChange k k₁ :=
  pullback.lift_snd _ _ _

private theorem isPullback_fourierPlaneBaseChange_snd :
    IsPullback (fourierPlaneBaseChange k k₁) (affinePlane.snd k₁)
      (affinePlane.snd k) (lineChange k k₁) := by
  let π := affineLine k ↘ Spec (.of k)
  let π₁ := affineLine k₁ ↘ Spec (.of k₁)
  have h : IsPullback (lineChange k k₁) π₁ π (constantMap k k₁) :=
    AffineSpace.isPullback_map _
  have h₁ : IsPullback (affinePlane.fst k₁ ≫ lineChange k k₁)
      (affinePlane.snd k₁) π (π₁ ≫ constantMap k k₁) :=
    (IsPullback.of_hasPullback π₁ π₁).paste_horiz h
  rw [← fourierPlaneBaseChange_fst, ← fourierLineBaseChange_over] at h₁
  exact h₁.of_right (fourierPlaneBaseChange_snd k k₁) (IsPullback.of_hasPullback π π)

private theorem fourierPlaneBaseChange_stdPairing :
    (fourierPlaneBaseChange k k₁).appTop
        (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)) := by
  rw [AffineSpace.stdPairing, AffineSpace.stdPairing, Fintype.sum_unique, Fintype.sum_unique]
  let x := AffineSpace.coord (Spec (.of k)) (default : PUnit.{u + 1})
  let x₁ := AffineSpace.coord (Spec (.of k₁)) (default : PUnit.{u + 1})
  change (fourierPlaneBaseChange k k₁).appTop
      ((affinePlane.fst k).appTop x * (affinePlane.snd k).appTop x) =
    (affinePlane.fst k₁).appTop x₁ * (affinePlane.snd k₁).appTop x₁
  have hx : (lineChange k k₁).appTop x = x₁ := AffineSpace.map_appTop_coord _ _
  have hfst := congrArg (fun f : affinePlane k₁ ⟶ affineLine k => f.appTop x)
    (fourierPlaneBaseChange_fst k k₁)
  have hsnd := congrArg (fun f : affinePlane k₁ ⟶ affineLine k => f.appTop x)
    (fourierPlaneBaseChange_snd k k₁)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx] at hfst hsnd
  rw [map_mul, hfst, hsnd]

end Geometry

section Constructible

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]

private instance : IsFinite (constantMap k k₁) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

private abbrev restrictConstants (X : Over (Spec (.of k₁))) : Over (Spec (.of k)) :=
  Over.mk (X.hom ≫ constantMap k k₁)

private instance (X : Over (Spec (.of k₁))) [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (restrictConstants k k₁ X).hom :=
  inferInstanceAs (LocallyOfFiniteType (X.hom ≫ constantMap k k₁))

private instance (X : Over (Spec (.of k₁))) [QuasiCompact X.hom] :
    QuasiCompact (restrictConstants k k₁ X).hom :=
  inferInstanceAs (QuasiCompact (X.hom ≫ constantMap k k₁))

private instance (X : Over (Spec (.of k₁))) [IsSeparated X.hom] :
    IsSeparated (restrictConstants k k₁ X).hom :=
  inferInstanceAs (IsSeparated (X.hom ≫ constantMap k k₁))

private abbrev restrictConstantsHom {X Y : Over (Spec (.of k₁))} (f : X ⟶ Y) :
    restrictConstants k k₁ X ⟶ restrictConstants k k₁ Y :=
  Over.homMk f.left (show f.left ≫ Y.hom ≫ constantMap k k₁ = X.hom ≫ constantMap k k₁ by
    rw [← Category.assoc, Over.w])

private abbrev lineChangeOver : restrictConstants k k₁ (fourierLine k₁) ⟶ fourierLine k :=
  Over.homMk (fourierLineBaseChange k k₁) (fourierLineBaseChange_over k k₁)

private abbrev planeChangeOver : restrictConstants k k₁ (fourierPlane k₁) ⟶ fourierPlane k :=
  Over.homMk (fourierPlaneBaseChange k k₁) (by
    change fourierPlaneBaseChange k k₁ ≫
        affinePlane.fst k ≫ (affineLine k ↘ Spec (.of k)) =
      (affinePlane.fst k₁ ≫ (affineLine k₁ ↘ Spec (.of k₁))) ≫ constantMap k k₁
    rw [fourierPlaneBaseChange_fst_assoc, fourierLineBaseChange_over, Category.assoc])

omit [Fintype k] [Fintype k₁] in
private theorem isPullback_planeChangeOver :
    IsPullback (planeChangeOver k k₁) (restrictConstantsHom k k₁ (fourierSecondProjection k₁))
      (fourierSecondProjection k) (lineChangeOver k k₁) :=
  IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext (fourierPlaneBaseChange_snd k k₁))
    (isPullback_fourierPlaneBaseChange_snd k k₁)

omit [Fintype k] [Fintype k₁] in
private theorem planeChangeOver_firstProjection :
    planeChangeOver k k₁ ≫ fourierFirstProjection k =
      restrictConstantsHom k k₁ (fourierFirstProjection k₁) ≫ lineChangeOver k k₁ :=
  Over.OverMorphism.ext (fourierPlaneBaseChange_fst k k₁)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private abbrev planePullback (K : Type u) [Field K] : Scheme.{u} :=
  pullback (affineLine K ↘ Spec (.of K)) (affineLine K ↘ Spec (.of K))

private abbrev planePullbackOver (K : Type u) [Field K] :
    (planePullback K).Over (Spec (.of K)) :=
  ⟨pullback.fst _ _ ≫ affineLine K ↘ Spec (.of K)⟩

private abbrev planePullbackOverOriginal : (planePullback k₁).Over (Spec (.of k)) :=
  ⟨(planePullbackOver k₁).hom ≫ constantMap k k₁⟩

attribute [local irreducible] condensedArtinSchreierSheaf

private abbrev extendedPairingSheaf (ψ : AddChar k (PadicAlgCl ℓ)) :=
  letI := planePullbackOverOriginal k k₁
  condensedArtinSchreierSheafOf Λ k (planePullback k₁) (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)))

omit [Fintype k₁] [Fact (ringChar k₁ ≠ ℓ)] in
private theorem nonempty_kernelPullbackOfPairing (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (((schemeUpperStar ℓ (fourierPlaneBaseChange k k₁)).obj
        (arithmeticFourierKernel k ℓ ψ)).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (extendedPairingSheaf k k₁ ℓ ψ)) := by
  let := planePullbackOver k
  let := planePullbackOverOriginal k k₁
  let f : planePullback k₁ ⟶ planePullback k := fourierPlaneBaseChange k k₁
  have : f.IsOver (Spec (.of k)) := by
    constructor
    change (planeChangeOver k k₁).left ≫ (fourierPlane k).hom =
      (restrictConstants k k₁ (fourierPlane k₁)).hom
    exact (planeChangeOver k k₁).w
  have e := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback
    Λ k f (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))
  rw [show f.appTop _ = _ from fourierPlaneBaseChange_stdPairing k k₁] at e
  exact e

omit [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)] in
private theorem nonempty_pairingSheafChangeIso
    (ψ : AddChar k (PadicAlgCl ℓ)) (ψ₁ : AddChar k₁ (PadicAlgCl ℓ))
    (e : (CondensedRing.upperStar Λ (AffineSpace.map PUnit.{u + 1} (constantMap k k₁))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      condensedArtinSchreierSheaf Λ k₁ (condensedFourierCharacter k₁ ℓ ψ₁)) :
    letI := planePullbackOver k₁
    Nonempty (extendedPairingSheaf k k₁ ℓ ψ ≅
      condensedArtinSchreierSheafOf Λ k₁ (planePullback k₁) (condensedFourierCharacter k₁ ℓ ψ₁)
        (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)))) :=
  nonempty_artinSchreierSheafOfIsoOfLineChange k k₁ Λ (X := planePullback k₁)
    (p := planePullbackOverOriginal k k₁) (p₁ := planePullbackOver k₁)
    (constantMap k k₁) rfl
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k₁)))
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter k₁ ℓ ψ₁) e

private theorem nonempty_kernelChangeObjIso (ψ : AddChar k (PadicAlgCl ℓ))
    (ψ₁ : AddChar k₁ (PadicAlgCl ℓ))
    (e : (CondensedRing.upperStar Λ (AffineSpace.map PUnit.{u + 1} (constantMap k k₁))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      condensedArtinSchreierSheaf Λ k₁ (condensedFourierCharacter k₁ ℓ ψ₁)) :
    Nonempty (((schemeUpperStar ℓ (fourierPlaneBaseChange k k₁)).obj
      (arithmeticFourierKernel k ℓ ψ)).obj ≅ (arithmeticFourierKernel k₁ ℓ ψ₁).obj) := by
  obtain ⟨e₀⟩ := nonempty_kernelPullbackOfPairing k k₁ ℓ ψ
  obtain ⟨e₁⟩ := nonempty_pairingSheafChangeIso k k₁ ℓ ψ ψ₁ e
  exact ⟨e₀ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e₁⟩

private def kernelChangeIso (ψ : AddChar k (PadicAlgCl ℓ)) (ψ₁ : AddChar k₁ (PadicAlgCl ℓ))
    (e : (CondensedRing.upperStar Λ (AffineSpace.map PUnit.{u + 1} (constantMap k k₁))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      condensedArtinSchreierSheaf Λ k₁ (condensedFourierCharacter k₁ ℓ ψ₁)) :
    (schemeUpperStar ℓ (fourierPlaneBaseChange k k₁)).obj (arithmeticFourierKernel k ℓ ψ) ≅
      arithmeticFourierKernel k₁ ℓ ψ₁ :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (Classical.choice (nonempty_kernelChangeObjIso k k₁ ℓ ψ ψ₁ e))

/-- Arithmetic Fourier base change follows from the comparison of Artin–Schreier sheaves on
the affine line for the two characters. -/
def fourierFiniteBaseChangeOfArtinSchreierIso
    (ψ : AddChar k (PadicAlgCl ℓ)) (ψ₁ : AddChar k₁ (PadicAlgCl ℓ))
    (e : (CondensedRing.upperStar Λ (AffineSpace.map PUnit.{u + 1} (constantMap k k₁))).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ)) ≅
      condensedArtinSchreierSheaf Λ k₁ (condensedFourierCharacter k₁ ℓ ψ₁)) :
    boundedConstructibleArithmeticFourier k ℓ ψ ⋙ schemeUpperStar ℓ (fourierLineBaseChange k k₁) ≅
      schemeUpperStar ℓ (fourierLineBaseChange k k₁) ⋙
        boundedConstructibleArithmeticFourier k₁ ℓ ψ₁ := by
  let A := boundedConstructibleUpperStar Λ ℓ (lineChangeOver k k₁)
  let B := boundedConstructibleUpperStar Λ ℓ (planeChangeOver k k₁)
  let P := boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k)
  let P₁ := boundedConstructibleUpperStar Λ ℓ
    (restrictConstantsHom k k₁ (fourierFirstProjection k₁))
  let Q := boundedConstructibleLowerShriekOfCompactification ℓ (fourierProjectionCompactification k)
  let Q₁ := boundedConstructibleLowerShriekOfCompactification ℓ
    (f := restrictConstantsHom k k₁ (fourierSecondProjection k₁))
    (fourierProjectionCompactification k₁)
  let K := arithmeticFourierKernel k ℓ ψ
  let K₁ := arithmeticFourierKernel k₁ ℓ ψ₁
  let R := tensorRight K
  let T := tensorRight (B.obj K)
  let T₁ := tensorRight K₁
  let S₀ := shiftFunctor Dᵇc((fourierLine k).left)⟦Λ⟧ (1 : ℤ)
  let S := shiftFunctor Dᵇc((fourierLine k₁).left)⟦Λ⟧ (1 : ℤ)
  letI : B.Monoidal := inferInstanceAs
    ((boundedConstructibleUpperStar Λ ℓ (planeChangeOver k k₁)).Monoidal)
  have hP : P ⋙ B ≅ A ⋙ P₁ :=
    (boundedConstructibleUpperStarComp Λ ℓ (planeChangeOver k k₁) (fourierFirstProjection k)).symm ≪≫
      eqToIso (congrArg (boundedConstructibleUpperStar Λ ℓ)
        (planeChangeOver_firstProjection k k₁)) ≪≫
      boundedConstructibleUpperStarComp Λ ℓ
        (restrictConstantsHom k k₁ (fourierFirstProjection k₁)) (lineChangeOver k k₁)
  have hT : T ≅ T₁ :=
    (tensoringRight _).mapIso (kernelChangeIso k k₁ ℓ ψ ψ₁ e)
  have shiftIso : S₀ ⋙ A ≅ A ⋙ S :=
    (boundedConstructibleUpperStar Λ ℓ (lineChangeOver k k₁)).commShiftIso (1 : ℤ)
  have shriekIso : Q ⋙ A ≅ B ⋙ Q₁ :=
    compactSupportBaseChangeIso ℓ (isPullback_planeChangeOver k k₁)
      (fourierProjectionCompactification k) (fourierProjectionCompactification k₁)
  have tensorIso : R ⋙ B ≅ B ⋙ T := (Functor.Monoidal.commTensorRight B K).symm
  change (P ⋙ R ⋙ Q ⋙ S₀) ⋙ A ≅ A ⋙ P₁ ⋙ T₁ ⋙ Q₁ ⋙ S
  exact (Functor.associator P (R ⋙ Q ⋙ S₀) A) ≪≫
    Functor.isoWhiskerLeft P ((Functor.associator R (Q ⋙ S₀) A) ≪≫
      Functor.isoWhiskerLeft R ((Functor.associator Q S₀ A) ≪≫
        Functor.isoWhiskerLeft Q shiftIso)) ≪≫
    Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft R
      ((Functor.associator Q A S).symm ≪≫ Functor.isoWhiskerRight shriekIso S ≪≫
        Functor.associator B Q₁ S)) ≪≫
    Functor.isoWhiskerLeft P
      ((Functor.associator R B (Q₁ ⋙ S)).symm ≪≫
        Functor.isoWhiskerRight tensorIso (Q₁ ⋙ S) ≪≫ Functor.associator B T (Q₁ ⋙ S)) ≪≫
    (Functor.associator P B (T ⋙ Q₁ ⋙ S)).symm ≪≫
    Functor.isoWhiskerRight hP (T ⋙ Q₁ ⋙ S) ≪≫
    Functor.isoWhiskerLeft (A ⋙ P₁) (Functor.isoWhiskerRight hT (Q₁ ⋙ S)) ≪≫
    Functor.associator A P₁ (T₁ ⋙ Q₁ ⋙ S)

end Constructible

end Langlands.Henniart.Laumon
