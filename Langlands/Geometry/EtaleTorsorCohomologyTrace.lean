import Langlands.Geometry.EtaleTorsorSectionTrace
import Langlands.Geometry.EtaleDerivedPullbackFunctoriality

/-! # Trace on étale cohomology along a finite geometric étale torsor -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

section RightDerived

variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type*} [Category* D] [Abelian D]

namespace Langlands.Geometry.EtaleTorsorTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

omit [HasInjectiveResolutions C] in
theorem mapHomologicalComplex_sum_app {F G : C ⥤ D} [F.Additive] [G.Additive] {ι : Type*}
    (s : Finset ι) (α : ι → (F ⟶ G)) (K : CochainComplex C ℕ) :
    (NatTrans.mapHomologicalComplex (∑ i ∈ s, α i) (ComplexShape.up ℕ)).app K =
      ∑ i ∈ s, (NatTrans.mapHomologicalComplex (α i) (ComplexShape.up ℕ)).app K := by
  ext k
  change (∑ i ∈ s, α i).app (K.X k) = (HomologicalComplex.Hom.fAddMonoidHom k)
    (∑ i ∈ s, (NatTrans.mapHomologicalComplex (α i) (ComplexShape.up ℕ)).app K)
  rw [map_sum, NatTrans.app_sum]
  rfl

omit [HasInjectiveResolutions C] in
theorem mapHomologicalComplex_nsmul_app {F G : C ⥤ D} [F.Additive] [G.Additive]
    (k : ℕ) (α : F ⟶ G) (K : CochainComplex C ℕ) :
    (NatTrans.mapHomologicalComplex (k • α) (ComplexShape.up ℕ)).app K =
      k • (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K := by
  ext i
  rw [HomologicalComplex.nsmul_f_apply]
  exact NatTrans.app_nsmul _ _ _

/-- Right derived natural transformations are additive in finite sums. -/
theorem rightDerived_sum {F G : C ⥤ D} [F.Additive] [G.Additive] {ι : Type*}
    (s : Finset ι) (α : ι → (F ⟶ G)) (n : ℕ) :
    NatTrans.rightDerived (∑ i ∈ s, α i) n = ∑ i ∈ s, NatTrans.rightDerived (α i) n := by
  ext X
  rw [NatTrans.app_sum, InjectiveResolution.rightDerived_app_eq _ (injectiveResolution X),
    mapHomologicalComplex_sum_app, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InjectiveResolution.rightDerived_app_eq _ (injectiveResolution X)]

/-- Right derived natural transformations commute with multiplication by natural numbers. -/
theorem rightDerived_nsmul {F G : C ⥤ D} [F.Additive] [G.Additive]
    (k : ℕ) (α : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (k • α) n = k • NatTrans.rightDerived α n := by
  ext X
  rw [NatTrans.app_nsmul, InjectiveResolution.rightDerived_app_eq _ (injectiveResolution X),
    InjectiveResolution.rightDerived_app_eq _ (injectiveResolution X),
    mapHomologicalComplex_nsmul_app, Functor.map_nsmul, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul]

end Langlands.Geometry.EtaleTorsorTrace

end RightDerived

namespace Langlands.Geometry.EtaleTorsorTrace

open AlgebraicGeometry Opposite
open Langlands.Cohomology Langlands.Shimura.Coefficients Langlands.Geometry.EtalePullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] (P : Action X.Etale Γ)
variable (R : Type u) [CommRing R] [Fintype Γ] (hP : IsFiniteGeometricTorsor X P)

/-- The trace on étale cohomology from the total scheme of a finite geometric étale torsor
to its base. -/
def cohomologyTrace (q : ℕ) :
    restriction (proj P) (ModuleCat.{u} R) ⋙ EtaleDerivedSections.cohomology P.V.left R q ⟶
      EtaleDerivedSections.cohomology X R q :=
  (restrictionDerivedIso (proj P) R q).inv ≫ NatTrans.rightDerived (sectionTrace P R hP) q

/-- The cohomology trace computed on any injective resolution. -/
theorem cohomologyTrace_app_ofResolution {F : EtaleDerivedSections.ModuleSheaf X R}
    (I : InjectiveResolution F) (q : ℕ) :
    (cohomologyTrace P R hP q).app F =
      ((restrictedResolution (proj P) R I).isoRightDerivedObj
          (EtaleDerivedSections.sections P.V.left R) q).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) q).map
          ((NatTrans.mapHomologicalComplex (sectionTrace P R hP) _).app I.cocomplex) ≫
        (I.isoRightDerivedObj (EtaleDerivedSections.sections X R) q).inv := by
  have h1 : (restrictionDerivedIso (proj P) R q).inv.app F =
      (restrictionDerivedIsoOfResolution (proj P) R I q).inv := by
    rw [← cancel_epi (restrictionDerivedIsoOfResolution (proj P) R I q).hom, Iso.hom_inv_id,
      ← restrictionDerivedIso_app_ofResolution, Iso.hom_inv_id_app]
  dsimp only [cohomologyTrace, NatTrans.comp_app]
  rw [h1, InjectiveResolution.rightDerived_app_eq _ I]
  dsimp only [restrictionDerivedIsoOfResolution, Iso.trans_inv, Iso.symm_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Pulling back to the total scheme and then tracing is multiplication by the order of the
group. -/
theorem cohomologyMap_cohomologyTrace (q : ℕ) :
    cohomologyMap (proj P) R q ≫ cohomologyTrace P R hP q = Fintype.card Γ • 𝟙 _ := by
  dsimp only [cohomologyMap, cohomologyTrace]
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.rightDerived_comp,
    sectionsMap_sectionTrace, rightDerived_nsmul, NatTrans.rightDerived_id]
  rfl

/-- Tracing and then pulling back to the total scheme is the sum of the maps of the deck
transformations. -/
theorem cohomologyTrace_cohomologyMap (q : ℕ) (F : EtaleDerivedSections.ModuleSheaf X R) :
    (cohomologyTrace P R hP q).app F ≫ (cohomologyMap (proj P) R q).app F =
      ∑ γ : Γ, cohomologyMapWithCoefficients (deck P γ) R q ((deckCoeff P R γ).hom.app F) := by
  let I := injectiveResolution F
  let J := restrictedResolution (proj P) R I
  rw [cohomologyTrace_app_ofResolution P R hP I, cohomologyMap_app_ofResolution _ R I]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hc : (NatTrans.mapHomologicalComplex (sectionTrace P R hP) _).app I.cocomplex ≫
      resolutionSectionsMap (proj P) R I =
        ∑ γ : Γ, (NatTrans.mapHomologicalComplex (deckSections P R γ) _).app I.cocomplex := by
    rw [← mapHomologicalComplex_sum_app, ← sectionTrace_sectionsMap, resolutionSectionsMap,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]
  rw [← Functor.map_comp_assoc, hc, Functor.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  let φ : (restrictedResolution (deck P γ) R J).cocomplex ⟶ J.cocomplex :=
    (NatTrans.mapHomologicalComplex (deckCoeff P R γ).hom _).app I.cocomplex
  rw [cohomologyMapWithCoefficients_ofResolutions (deck P γ) R q _ J J φ]
  · rfl
  · exact (deckCoeff P R γ).hom.naturality (I.ι.f 0)

end Langlands.Geometry.EtaleTorsorTrace
