import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleFrobeniusCorrespondencePackage
import WeilConjectures.TraceFormula.CompactPullback

/-! # The global cohomology operator of the Frobenius correspondence -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleTorsorTrace
open LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

section ProEtale

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)] {X Y : SeparatedFiniteType Ω}

set_option maxHeartbeats 600000 in
private theorem etaleCounit_toPoint (f : Y.base ⟶ X.base) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.base.left ⟶ Y.base.left)}
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction f.left ρ)
    (M : Realized ℓ X.base.left) :
    (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map
        ((torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ f).inv.app _ ≫
      (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
        ((boundedConstructibleUpperShriekAdjunction ℓ f).counit.app M) =
    proEtaleGaloisTrace ℓ f hρ hmul hgal M := by
  have hn := (boundedConstructibleLowerShriekCompToPoint ℓ f).inv.naturality
    ((torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, proEtaleGaloisTrace, ← Functor.map_comp,
    lowerShriek_map_torsorUpperStarToUpperShriek_comp_counit]

set_option maxHeartbeats 900000 in
private theorem globalOperatorMk_comp_of_etale (f d : Y.base ⟶ X.base)
    (F : X.base ⟶ X.base) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.base.left ⟶ Y.base.left)}
    (hρ : ∀ i, ρ i ≫ f.left = f.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction f.left ρ) [IsProper d.left] [IsProper F.left]
    [IsProper (d ≫ F).left] {M : Realized ℓ X.base.left}
    (φ : (ordinaryPullback ℓ F).obj M ⟶ M)
    (v : (ordinaryPullback ℓ d).obj M ⟶ (ordinaryPullback ℓ f).obj M) :
    Correspondence.globalOperatorMk M Y.base f (d ≫ F)
      ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ d F).hom.app M ≫
        (ordinaryPullback ℓ d).map φ ≫ v ≫
        (torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M) =
    (proEtalePullback ℓ F M ≫ (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map φ) ≫
      (proEtalePullback ℓ d M ≫ (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).map v) ≫
      proEtaleGaloisTrace ℓ f hρ hmul hgal M := by
  let pushY := boundedConstructibleLowerShriek ℓ (toPoint Y.base)
  let e := boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ d F
  have hpull :
      proEtalePullback ℓ (d ≫ F) M ≫ pushY.map (e.hom.app M) =
        proEtalePullback ℓ F M ≫ proEtalePullback ℓ d ((ordinaryPullback ℓ F).obj M) := by
    simp only [proEtalePullback, ← compactPullback_app, compactPullback_comp_app,
      Category.assoc]
    change _ ≫ _ ≫ pushY.map (e.inv.app M) ≫ pushY.map (e.hom.app M) = _
    rw [← pushY.map_comp, Iso.inv_hom_id_app, pushY.map_id, Category.comp_id]
  have hnat :
      (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map φ ≫ proEtalePullback ℓ d M =
        proEtalePullback ℓ d ((ordinaryPullback ℓ F).obj M) ≫
          pushY.map ((ordinaryPullback ℓ d).map φ) := by
    simpa only [compactPullback_app, proEtalePullback] using compactPullback_naturality ℓ d φ
  calc
    _ = proEtalePullback ℓ (d ≫ F) M ≫
        pushY.map (e.hom.app M ≫ (ordinaryPullback ℓ d).map φ ≫ v ≫
          (torsorUpperStarToUpperShriek ℓ f hρ hmul hgal).app M) ≫
        (boundedConstructibleLowerShriekCompToPoint ℓ f).inv.app _ ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
          ((boundedConstructibleUpperShriekAdjunction ℓ f).counit.app M) := by
      simp only [Correspondence.globalOperatorMk, proEtalePullback, pushY, e, Category.assoc]
    _ = _ := by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hpull, etaleCounit_toPoint, ← reassoc_of% hnat]

end ProEtale

/-- In every cohomological degree the packaged global operator intertwines with
the scalar extension of the λ-adic global operator. -/
def PackageCohomologyComparisonStatement
    {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper (Over.mk s).hom]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    [IsProper c₂'] [IsProper Fj]
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪)
    (i : ℕ) : Prop :=
    let XΩ := SeparatedFiniteType.of (Over.mk s)
    letI : IsProper XΩ.base.hom := ‹IsProper (Over.mk s).hom›
    let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v
    letI : IsProper c.c₂.left := inferInstanceAs (IsProper (c₂' ≫ Fj))
    let e := (B.cohomologyIso XΩ i).hom.app S
    (extendedLambdaModules A).map (globalOperator P hP i φ v) ≫ e =
      e ≫ (pointGrade ℓ Ω i).map c.globalOperator

set_option maxHeartbeats 1500000 in
theorem packageCohomologyComparison
    {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {A : CoefficientPresentation ℓ 𝒪 K}
    {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsProper (Over.mk s).hom]
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ)
    (hP : IsFiniteGeometricTorsor X P) [IsFinite P.V.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)]
    [HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω))
    (S : LisseSystems 𝒪 X) {c₂' : P.V.left ⟶ X} {Fj : X ⟶ X}
    [IsProper c₂'] [IsProper Fj]
    (hc₂' : c₂' ≫ s = P.V.hom ≫ s) (hFjΩ : Fj ≫ s = s)
    (φ : S.obj ⋙ inverseImage Fj 𝒪 ⟶ S.obj)
    (v : S.obj ⋙ inverseImage c₂' 𝒪 ⟶ S.obj ⋙ inverseImage P.V.hom 𝒪)
    (i : ℕ) : PackageCohomologyComparisonStatement s P hP B S hc₂' hFjΩ φ v i := by
  let XΩ := SeparatedFiniteType.of (Over.mk s)
  let YΩ := torsorTotal XΩ P
  let f := torsorProjection XΩ P
  let d : YΩ.base ⟶ XΩ.base := packageUntwistedSecondLeg s P c₂' hc₂'
  let F : XΩ.base ⟶ XΩ.base := packageFrobenius s Fj hFjΩ
  have : IsProper XΩ.base.hom := ‹IsProper (Over.mk s).hom›
  have : IsProper YΩ.base.hom := inferInstanceAs (IsProper (P.V.hom ≫ XΩ.base.hom))
  have : IsProper d.left := ‹IsProper c₂'›
  have : IsProper F.left := ‹IsProper Fj›
  have : IsProper (d ≫ F).left := inferInstanceAs (IsProper (c₂' ≫ Fj))
  have : Etale f.left := P.V.prop
  have : IsFinite f.left := hP.2.1
  have : Surjective f.left := ⟨hP.2.2.1⟩
  let _ : HasDerivedCategory.{wX} (ModuleSheaf XΩ.base.left 𝒪) :=
    ‹HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)›
  let _ : HasDerivedCategory.{wC} (ModuleSheaf YΩ.base.left 𝒪) :=
    ‹HasDerivedCategory.{wC} (ModuleSheaf P.V.left 𝒪)›
  let T := (B.realization.pull f.left).obj S
  let a : (B.realization.pull F.left).obj S ⟶ S := ObjectProperty.homMk φ
  let b : (B.realization.pull d.left).obj S ⟶ T := ObjectProperty.homMk v
  let M := (B.realization.realize XΩ).obj S
  let pushX := boundedConstructibleLowerShriek ℓ (toPoint XΩ.base)
  let pushY := boundedConstructibleLowerShriek ℓ (toPoint YΩ.base)
  let c := packageCorrespondence s P hP hc₂' hFjΩ B.realization S φ v
  have : IsProper c.c₂.left := ‹IsProper (d ≫ F).left›
  let gF := Functor.whiskerLeft S.obj (cohomologyPullback Fj 𝒪 i) ≫
    Functor.whiskerRight φ (cohomology X 𝒪 i)
  let gd := Functor.whiskerLeft S.obj (cohomologyPullback c₂' 𝒪 i) ≫
    Functor.whiskerRight v (cohomology P.V.left 𝒪 i)
  let gf := Functor.whiskerLeft S.obj (inverseImageTrace P 𝒪 hP i)
  let uF := proEtalePullback ℓ F M ≫ pushX.map (B.realization.pullbackCoefficient F a)
  let ud := proEtalePullback ℓ d M ≫ pushY.map (B.realization.pullbackCoefficient d b)
  let uf := pushY.map ((B.realization.pullbackIso f).inv.app S) ≫ proEtaleTrace ℓ XΩ P hP M
  have hetale : globalOperator P hP i φ v = gF ≫ gd ≫ gf := by
    simp only [globalOperator, gF, gd, gf, Category.assoc]
  have hpro : c.globalOperator = uF ≫ ud ≫ uf := by
    rw [Correspondence.globalOperator_eq_globalOperatorMk]
    calc
      _ = uF ≫
          (proEtalePullback ℓ d M ≫ pushY.map (B.realization.pullbackMap d f b)) ≫
          proEtaleTrace ℓ XΩ P hP M :=
        globalOperatorMk_comp_of_etale f d F
          (deck_inv_comp P) (deck_inv_comp_deck_inv P) (isGaloisAction_deck_inv P hP)
          (B.realization.pullbackCoefficient F a) (B.realization.pullbackMap d f b)
      _ = _ := by
        simp only [uF, ud, uf, RealizationData.pullbackMap, Functor.map_comp, Category.assoc]
  let eX := (B.cohomologyIso XΩ i).hom.app S
  let eY := (B.cohomologyIso YΩ i).hom.app T
  have hF : (extendedLambdaModules A).map gF ≫ eX = eX ≫ (pointGrade ℓ Ω i).map uF :=
    (B.cohomologyEndomorphism XΩ F i) S S a
  have hd : (extendedLambdaModules A).map gd ≫ eY = eX ≫ (pointGrade ℓ Ω i).map ud :=
    (B.cohomologyPullback d i) S T b
  have hf : (extendedLambdaModules A).map gf ≫ eX = eY ≫ (pointGrade ℓ Ω i).map uf :=
    B.cohomologyTrace XΩ P hP i S
  change (extendedLambdaModules A).map (globalOperator P hP i φ v) ≫ eX =
    eX ≫ (pointGrade ℓ Ω i).map c.globalOperator
  rw [hetale, hpro]
  simp only [Functor.map_comp, Category.assoc]
  rw [hf, reassoc_of% hd, reassoc_of% hF]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
