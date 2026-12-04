import Langlands.Cohomology.RightDerivedSequence

/-! # Naturality in the functor of derived sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.DerivedPlus

universe w w' u v u' v'

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [EnoughInjectives C] {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- The transformation on bounded-below derived complexes of coefficient objects. -/
def derivedComplexMap : derivedComplex F ⟶ derivedComplex G :=
  Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor C 0) τ.rightDerivedFunctorPlus

private theorem derivedComplexIso_hom_commutes {X : C} (I : InjectiveResolution X) :
    (derivedComplexMap τ).app X ≫ (derivedComplexIso G I).hom =
      (derivedComplexIso F I).hom ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app (resolutionPlus I)) := by
  let K := resolutionPlus I
  have hu : τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) ≫
      inv (G.rightDerivedFunctorPlusUnit.app K) =
      inv (F.rightDerivedFunctorPlusUnit.app K) ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app K) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact τ.rightDerivedFunctorPlus_fac_app K
  have hn := τ.rightDerivedFunctorPlus.naturality (singleIsoOfResolution I).hom
  simp only [derivedComplexMap, derivedComplexIso, Functor.whiskerLeft_app, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← reassoc_of% hn, hu]

@[reassoc]
private theorem homologyResolutionIso_hom_commutes {X : C} (I : InjectiveResolution X) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map ((derivedComplexMap τ).app X) ≫
        (homologyResolutionIso G I n).hom =
      (homologyResolutionIso F I n).hom ≫ HomologicalComplex.homologyMap
        (τ.mapCochainComplexPlus.app (resolutionPlus I)).hom n := by
  let a := τ.mapCochainComplexPlus.app (resolutionPlus I)
  have h₂ := (DerivedCategory.Plus.QCompιIso D).hom.naturality a
  have h₃ := (DerivedCategory.homologyFunctorFactors D n).hom.naturality a.hom
  simp only [Functor.comp_map] at h₂ h₃
  simp only [homologyResolutionIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Functor.map_comp_assoc, derivedComplexIso_hom_commutes τ I, Functor.map_comp, Category.assoc]
  change _ ≫ (DerivedCategory.homologyFunctor D n).map _ ≫
    (DerivedCategory.homologyFunctor D n).map _ ≫ _ = _
  rw [← Functor.map_comp_assoc, h₂, Functor.map_comp, Category.assoc]
  erw [h₃]
  simp only [Category.assoc]
  rfl

omit [HasDerivedCategory C] [EnoughInjectives C] [HasDerivedCategory D] in
private theorem mapExtendIso_hom_commutes (K : CochainComplex C ℕ) :
    HomologicalComplex.extendMap ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K)
        ComplexShape.embeddingUpNat ≫ (mapExtendIso G K ComplexShape.embeddingUpNat).hom =
      (mapExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app (K.extend ComplexShape.embeddingUpNat) := by
  ext i
  change HomologicalComplex.extend.mapX ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K)
      (ComplexShape.embeddingUpNat.r i) ≫
        (extendXMapIso G K (ComplexShape.embeddingUpNat.r i)).hom =
      (extendXMapIso F K (ComplexShape.embeddingUpNat.r i)).hom ≫
        τ.app (HomologicalComplex.extend.X K (ComplexShape.embeddingUpNat.r i))
  generalize ComplexShape.embeddingUpNat.r i = j
  cases j with
  | none => exact (HomologicalComplex.extend.isZero_X _ rfl).eq_of_src _ _
  | some j =>
    change τ.app (K.X j) ≫ 𝟙 _ = 𝟙 _ ≫ τ.app (K.X j)
    rw [Category.comp_id, Category.id_comp]

/-- Cohomology of the derived transformation agrees with the transformation of ordinary
right-derived functors, computed with any injective resolution. -/
@[reassoc]
theorem homologyIso_hom_commutes {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D n).map ((derivedComplexMap τ).app X) ≫
        (homologyIso G I n).hom =
      (homologyIso F I n).hom ≫ (NatTrans.rightDerived τ n).app X := by
  let a := (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let b := (τ.mapCochainComplexPlus.app (resolutionPlus I)).hom
  let eG := mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat
  let eF := mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat
  let bZ := (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
    (I.cocomplex.extend ComplexShape.embeddingUpNat)
  have hab : bZ ≫ eG.inv = eF.inv ≫ HomologicalComplex.extendMap a ComplexShape.embeddingUpNat := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (mapExtendIso_hom_commutes τ I.cocomplex).symm
  have hh := congrArg (fun m => HomologicalComplex.homologyMap m (n : ℤ)) hab
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have he := HomologicalComplex.extendHomologyIso_hom_naturality a ComplexShape.embeddingUpNat
    (j := n) (j' := (n : ℤ)) rfl
  have hI : HomologicalComplex.homologyMap a n ≫ (I.isoRightDerivedObj G n).inv =
      (I.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived τ n).app X := by
    rw [InjectiveResolution.rightDerived_app_eq τ I n, Iso.inv_hom_id_assoc]
    rfl
  simp only [homologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [homologyResolutionIso_hom_commutes_assoc τ I]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  change HomologicalComplex.homologyMap bZ (n : ℤ) ≫
    HomologicalComplex.homologyMap eG.inv (n : ℤ) ≫ _ = _
  rw [reassoc_of% hh, reassoc_of% he, hI]
  rfl

/-- The comparison with ordinary right-derived functors is natural in their section functors. -/
theorem homologyNatIso_hom_commutes (n : ℕ) :
    Functor.whiskerRight (derivedComplexMap τ) (DerivedCategory.Plus.homologyFunctor D n) ≫
        (homologyNatIso G n).hom =
      (homologyNatIso F n).hom ≫ NatTrans.rightDerived τ n := by
  apply NatTrans.ext
  funext X
  exact homologyIso_hom_commutes τ (injectiveResolution X) n

private def derivedTriangleMapBetweenFunctors {S : ShortComplex C} (hS : S.ShortExact) :
    derivedTriangle F hS ⟶ derivedTriangle G hS := by
  let a := τ.rightDerivedFunctorPlus
  apply DerivedCategory.Plus.ι.mapTriangle.map
  refine Pretriangulated.Triangle.homMk _ _ (a.app (singleTrianglePlus hS).obj₁)
    (a.app (singleTrianglePlus hS).obj₂) (a.app (singleTrianglePlus hS).obj₃)
    (a.naturality (singleTrianglePlus hS).mor₁) (a.naturality (singleTrianglePlus hS).mor₂) ?_
  simp only [Functor.mapTriangle_obj, Pretriangulated.Triangle.mk_mor₃, Category.assoc,
    NatTrans.shift_app_comm a (1 : ℤ) (singleTrianglePlus hS).obj₁, NatTrans.naturality_assoc]

/-- In the bounded-below derived category the connecting morphisms are natural
under a transformation of the two functors. -/
@[reassoc]
theorem derivedδ_commutes {S : ShortComplex C} (hS : S.ShortExact)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (DerivedCategory.Plus.homologyFunctor D n₀).map ((derivedComplexMap τ).app S.X₃) ≫
        derivedδ G hS n₀ n₁ h =
      derivedδ F hS n₀ n₁ h ≫
        (DerivedCategory.Plus.homologyFunctor D n₁).map ((derivedComplexMap τ).app S.X₁) :=
  (DerivedCategory.homologyFunctor D 0).homologySequenceδ_naturality
    (derivedTriangleMapBetweenFunctors τ hS) n₀ n₁ h

/-- Connecting morphisms of right-derived functors are natural under a transformation
of the original additive functors. -/
@[reassoc]
theorem rightDerivedδ_commutes {S : ShortComplex C} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    rightDerivedδ F hS n₀ n₁ h ≫ (NatTrans.rightDerived τ n₁).app S.X₁ =
      (NatTrans.rightDerived τ n₀).app S.X₃ ≫ rightDerivedδ G hS n₀ n₁ h := by
  have h₀ : (DerivedCategory.Plus.homologyFunctor D n₀).map ((derivedComplexMap τ).app S.X₃) ≫
      (homologyNatIso G n₀).hom.app S.X₃ =
    (homologyNatIso F n₀).hom.app S.X₃ ≫ (NatTrans.rightDerived τ n₀).app S.X₃ :=
    congr_app (homologyNatIso_hom_commutes τ n₀) S.X₃
  have h₁ : (DerivedCategory.Plus.homologyFunctor D n₁).map ((derivedComplexMap τ).app S.X₁) ≫
      (homologyNatIso G n₁).hom.app S.X₁ =
    (homologyNatIso F n₁).hom.app S.X₁ ≫ (NatTrans.rightDerived τ n₁).app S.X₁ :=
    congr_app (homologyNatIso_hom_commutes τ n₁) S.X₁
  have hℤ : (n₀ : ℤ) + 1 = (n₁ : ℤ) := by omega
  apply (cancel_epi ((homologyNatIso F n₀).hom.app S.X₃)).mp
  rw [← Category.assoc, homologyNatIso_hom_app_comp_rightDerivedδ, Category.assoc,
    ← h₁, ← derivedδ_commutes_assoc τ hS n₀ n₁ hℤ,
    ← homologyNatIso_hom_app_comp_rightDerivedδ, ← Category.assoc, h₀, Category.assoc]

end Langlands.Cohomology.DerivedPlus
