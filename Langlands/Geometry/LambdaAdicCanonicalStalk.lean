import Langlands.Geometry.LambdaAdicPointRealization
import Langlands.Geometry.LambdaAdicCanonicalPullbackProof
import Langlands.Geometry.LambdaAdicAmbientPullbackReduction
import Langlands.Geometry.LambdaAdicCoherentComparisonInputs

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz PullbackFamily

-- The same small-hom localization as in `LambdaAdicComparison`.
noncomputable local instance (priority := 30000) canonicalStalkDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

section Tower

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)]

instance isIso_ambientPullbackMap_point (x : Spec (.of Ω') ⟶ X) :
    IsIso (ambientPullbackMap P x) := by
  have : ∀ S, IsIso ((ambientPullbackMap P x).app S) :=
    fun S ↦ isIso_ambientPullbackMap_app P x S
  exact NatIso.isIso_of_isIso_app _

/-- The stalk comparison on towers at a geometric point `x`: the point computation of the
pulled-back tower, followed by the inverse of the canonical pullback comparison along `x`. -/
noncomputable def towerStalkMap (x : Spec (.of Ω') ⟶ X) :
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪) ⋙
        extendedLambdaModules P ⟶
      ambientRealization P X ⋙ (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor ⋙
        gradedHom ℓ Ω' 0 :=
  Functor.whiskerLeft ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (inverseImage x 𝒪))
      (pointRealizationMap P Ω') ≫
    Functor.whiskerRight (inv (ambientPullbackMap P x)) (gradedHom ℓ Ω' 0)

theorem isIso_towerStalkMap_app [IsLocalRing 𝒪] (x : Spec (.of Ω') ⟶ X)
    (T : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) (hT : IsLisseReductionSystem (T ⋙ inverseImage x 𝒪))
    (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) :
    IsIso ((towerStalkMap P x).app T) := by
  have := isIso_pointRealizationMap_app P Ω' (T ⋙ inverseImage x 𝒪)
    (fun n ↦ isIso_levelUnit_app P _ hT hℓ n.unop)
  simp only [towerStalkMap, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  exact IsIso.comp_isIso' this inferInstance

set_option maxHeartbeats 1000000 in
omit [IsSepClosed Ω'] in
/-- Compatibility of the tower stalk map with pullback along `f`, given the composition
coherence of the canonical pullback comparison. -/
theorem towerStalkMap_comp_of_integralLevel
    (hc : Comparison.RespectsComposition (integralLevelComparison P))
    {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (x : Spec (.of Ω') ⟶ Y) (f : Y ⟶ X) (T : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    (extendedLambdaModules P).map (Functor.whiskerLeft T
        (Functor.whiskerRight (inverseImageComp 𝒪 f x).inv (sections (Spec (.of Ω')) 𝒪))) ≫
      (towerStalkMap P x).app (T ⋙ inverseImage f 𝒪) =
    (towerStalkMap P (x ≫ f)).app T ≫
      (gradedHom ℓ Ω' 0).map
        ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x f).hom.app
          ((ambientRealization P X).obj T) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.map
          ((ambientPullbackMap P f).app T)) := by
  let φ : T ⋙ inverseImage (x ≫ f) 𝒪 ⟶ (T ⋙ inverseImage f 𝒪) ⋙ inverseImage x 𝒪 :=
    Functor.whiskerLeft T (inverseImageComp 𝒪 f x).inv ≫
      (Functor.associator T (inverseImage f 𝒪) (inverseImage x 𝒪)).inv
  have hφ : (extendedLambdaModules P).map (Functor.whiskerLeft T
        (Functor.whiskerRight (inverseImageComp 𝒪 f x).inv (sections (Spec (.of Ω')) 𝒪))) =
      (towerSections Ω' ⋙ extendedLambdaModules P).map φ := by
    rw [Functor.comp_map]
    congr 1
  have hB := ambientPullbackMap_comp_of_integralLevel P hc x f T
  have hN : (towerSections Ω' ⋙ extendedLambdaModules P).map φ ≫
      (pointRealizationMap P Ω').app (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (inverseImage x 𝒪)).obj (T ⋙ inverseImage f 𝒪)) =
      (pointRealizationMap P Ω').app (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (inverseImage (x ≫ f) 𝒪)).obj T) ≫
      (ambientRealization P (point Ω').left ⋙ gradedHom ℓ Ω' 0).map φ :=
    (pointRealizationMap P Ω').naturality φ
  have hcore : (ambientRealization P (Spec (.of Ω'))).map φ ≫
      inv ((ambientPullbackMap P x).app (T ⋙ inverseImage f 𝒪)) =
    inv ((ambientPullbackMap P (x ≫ f)).app T) ≫
      (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x f).hom.app
          ((ambientRealization P X).obj T) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.map
          ((ambientPullbackMap P f).app T) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hB]
    simp
  rw [hφ]
  simp only [towerStalkMap, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatIso.isIso_inv_app]
  rw [← Category.assoc, hN, Category.assoc, Category.assoc]
  congr 1
  rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (gradedHom ℓ Ω' 0).map hcore

end Tower

section Assembly

variable [IsLocalRing 𝒪] {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

variable {P} in
/-- The stalk comparison of realization data at a geometric point: the tower stalk map on the
underlying towers of lisse systems, an isomorphism since the pulled-back levels are discrete. -/
noncomputable def canonicalStalkIso (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    (D : RealizationData P (Ω := Ω)) (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω']
    [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left) :
    etaleStalk P x ≅ D.realize X ⋙ proEtaleStalk ℓ x 0 :=
  haveI : CompactSpace X.base.left := QuasiCompact.compactSpace_of_compactSpace X.base.hom
  haveI : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
  @asIso _ _ _ _ (Functor.whiskerLeft (ObjectProperty.ι _) (towerStalkMap P x) :
      etaleStalk P x ⟶ D.realize X ⋙ proEtaleStalk ℓ x 0)
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
      (fun S ↦ isIso_towerStalkMap_app P x S.obj (D.preservesLisse x S) hℓ))

variable {P} in
theorem canonicalStalkIso_hom_app (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    (D : RealizationData P (Ω := Ω)) (X : SeparatedFiniteType Ω) {Ω' : Type u} [Field Ω']
    [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ X.base.left)
    (S : LisseSystems 𝒪 X.base.left) :
    haveI : CompactSpace X.base.left := QuasiCompact.compactSpace_of_compactSpace X.base.hom
    haveI : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
    (canonicalStalkIso hℓ D X x).hom.app S = (towerStalkMap P x).app S.obj :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The stalk comparison for realization data with canonical pullbacks, given the composition
coherence of the finite-level pullback comparisons. -/
noncomputable def stalkComparisonOfIntegralLevel
    (hc : Comparison.RespectsComposition (integralLevelComparison P))
    (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    (D : RealizationData P (Ω := Ω)) (hD : D.HasCanonicalPullback) : StalkComparison P D where
  stalkIso X _ _ _ _ x := canonicalStalkIso hℓ D X x
  stalkPullback {X Y} f Ω' _ _ _ x S := by
    have : CompactSpace X.base.left := QuasiCompact.compactSpace_of_compactSpace X.base.hom
    have : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
    have : CompactSpace Y.base.left := QuasiCompact.compactSpace_of_compactSpace Y.base.hom
    have : QuasiSeparatedSpace Y.base.left := quasiSeparatedSpace_of_quasiSeparated Y.base.hom
    have h := towerStalkMap_comp_of_integralLevel P hc x f.left S.obj
    have hR : (proEtaleStalkComp ℓ x f ((D.realize X).obj S) 0).hom ≫
        (proEtaleStalk ℓ x 0).map ((D.pullbackIso f).hom.app S) =
      (gradedHom ℓ Ω' 0).map
        ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x f.left).hom.app
          ((ambientRealization P X.base.left).obj S.obj) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.map
          ((ambientPullbackMap P f.left).app S.obj)) := by
      rw [hD f]
      change (gradedHom ℓ Ω' 0).map
          ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x f.left).hom.app
            ((ambientRealization P X.base.left).obj S.obj) ≫
          (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.map (𝟙 _)) ≫
        (gradedHom ℓ Ω' 0).map
          ((upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.map
            ((ambientPullbackMap P f.left).app S.obj)) = _
      rw [CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
      rw [← CategoryTheory.Functor.map_comp]
    rw [canonicalStalkIso_hom_app, canonicalStalkIso_hom_app, hR]
    exact h

end Assembly

end Langlands.Geometry.LambdaAdicRealization
