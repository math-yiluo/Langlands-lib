import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.IntegralPointResidueModel
import Langlands.Correspondence.Laumon.IntegralCompactResidueComparison
import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsLowerStar
import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChange
import WeilConjectures.SixFunctors.Etale.Derived.Point
import WeilConjectures.CategoryTheory.DerivedCategory.Field.FieldComplexScalarExtension

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] ModuleCat.extendScalars_additive_succ

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

private abbrev moduleExtension {R S : Type (u + 1)} [CommRing R] [CommRing S] (ρ : R →+* S) :=
  ModuleCat.extendScalars.{u + 1, u + 1, u + 1} ρ

section ScalarExtension

variable {K L : Type (u + 1)} [Field K] [Field L] [Finite K] (ρ : K →+* L)

set_option maxHeartbeats 800000 in
private def etaleOpenExtensionIso {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} K) j) ⋙
        (Etale.sheafExtendScalars ρ Z).leftDerivedFunctor ≅
      (Etale.sheafExtendScalars ρ U).leftDerivedFunctor ⋙
        D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} L) j) := by
  let e := Functor.mapDerivedCategorySquareIso (Etale.upperStarRestrictScalarsIsoSheaf ρ j)
  let eK := Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} K) j
  let eL := Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} L) j
  let e' := Functor.isoWhiskerLeft _ eK ≪≫ e ≪≫ Functor.isoWhiskerRight eL.symm _
  exact ((conjugateIsoEquiv
    ((Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction K j).comp
      (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction ρ Z))
    ((Etale.leftDerivedEtaleSheafExtendScalarsAdjunction ρ U).comp
      (Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction L j))).symm e').symm

set_option maxHeartbeats 800000 in
private def etalePointSectionsExtensionIso (k : Type u) [Field k] [IsSepClosed k] :
    Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} K) (Spec (.of k)) ⋙
        DerivedCategory.fieldDerivedScalarExtension ρ ≅
      (Etale.sheafExtendScalars ρ (Spec (.of k))).leftDerivedFunctor ⋙
        Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} L) (Spec (.of k)) :=
  Adjunction.leftAdjointCompEquivalenceIso
    (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} L) (Spec (.of k))).asEquivalence
    (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} K) (Spec (.of k))).asEquivalence
    (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction ρ (Spec (.of k)))
    ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1} ρ).mapDerivedCategoryAdjunction)
    (Etale.derivedRestrictScalarsCompRightDerivedGlobalSectionsIso ρ).symm

set_option maxHeartbeats 1200000 in
private def etaleCompactSupportExtensionIso {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) [HasCompactification a]
    (B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K))) :
    (DerivedCategory.fieldDerivedScalarExtension ρ).obj
      ((Etale.compactlySupportedGlobalSections (ModuleCat.{u + 1} K) a).obj B) ≅
    (Etale.compactlySupportedGlobalSections (ModuleCat.{u + 1} L) a).obj
      ((Etale.sheafExtendScalars ρ X).leftDerivedFunctor.obj B) := by
  let c := HasCompactification.compactification a
  letI : Algebra K L := ρ.toAlgebra
  letI := c.isProper
  let J := D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} K) c.i)
  let G := Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} L) (Spec (.of k))
  let pK := Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} K) c.g
  let pL := Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} L) c.g
  let e := mateEquiv pK pL (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ c.g).hom
  haveI : IsIso (e.app (J.obj B)) :=
    Etale.isIso_mateEquiv_leftDerivedUpperStarEtaleSheafExtendScalarsIso_app K L c.g (J.obj B)
  let Rₖ := R(Etale.lowerStar (ModuleCat.{u + 1} K) c.g)
  let Rₗ := R(Etale.lowerStar (ModuleCat.{u + 1} L) c.g)
  exact (etalePointSectionsExtensionIso ρ k).app (Rₖ.obj (J.obj B)) ≪≫
    G.mapIso (asIso (e.app (J.obj B))) ≪≫
    (Rₗ ⋙ G).mapIso ((etaleOpenExtensionIso ρ c.i).app B)

end ScalarExtension

section Residue

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

private abbrev coefficientResidueField (_Y : Scheme.{u}) := ResidueFieldCoeff.{u} ℓ E.1
private abbrev coefficientIntegers (_Y : Scheme.{u}) := Shrink.{u + 1} (integers ℓ E.1)
private abbrev coefficientResidueHom (_Y : Scheme.{u}) := integralPointResidueHom.{u} ℓ E

local notation "κ" => coefficientResidueField ℓ E
local notation "R" => coefficientIntegers ℓ E
local notation "q" => coefficientResidueHom ℓ E
local notation "O" => Profinite.padicIntegersRingObj ℓ E.1

local instance : Field (ResidueFieldCoeff.{u} ℓ E.1) :=
  inferInstanceAs (Field (ULift.{u + 1} (integersResidueField ℓ E.1)))

local instance : Finite (ResidueFieldCoeff.{u} ℓ E.1) :=
  inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E.1)))

variable {Λ : Type (u + 1)} [Field Λ] [CharP Λ ℓ]

private lemma ker_integersResidue_le (φ : integers ℓ E.1 →+* Λ) :
    RingHom.ker (integersResidue ℓ E.1) ≤ RingHom.ker φ := by
  intro x hx
  have hx' : x ∈ IsLocalRing.maximalIdeal (integers ℓ E.1) :=
    (IsLocalRing.residue_eq_zero_iff x).1 (RingHom.mem_ker.mp hx)
  obtain ⟨n, hn⟩ := maximalIdeal_le_radical_span_natCast ℓ E.1 hx'
  have hℓ : Ideal.span {(ℓ : integers ℓ E.1)} ≤ RingHom.ker φ :=
    (Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.mpr (by
      rw [map_natCast, CharP.cast_eq_zero]))
  have hpow : φ (x ^ n) = 0 := RingHom.mem_ker.mp (hℓ hn)
  rw [map_pow] at hpow
  exact RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero hpow)

/-- The scalar map from the residue field induced by a map from the integers to a
field of characteristic `ℓ`. -/
def integralResidueCoefficientMap (φ : integers ℓ E.1 →+* Λ) :
    ResidueFieldCoeff.{u} ℓ E.1 →+* Λ :=
  ((integersResidue ℓ E.1).liftOfSurjective (integersResidue_surjective ℓ E.1)
    ⟨φ, ker_integersResidue_le ℓ E φ⟩).comp ULift.ringEquiv.toRingHom

theorem integralResidueCoefficientMap_comp (φ : integers ℓ E.1 →+* Λ) :
    (integralResidueCoefficientMap ℓ E φ).comp (integralPointResidueHom.{u} ℓ E) =
      φ.comp (shrinkRingEquiv.{0, u} ℓ E.1).symm.toRingHom := by
  ext x
  exact (integersResidue ℓ E.1).liftOfSurjective_comp_apply
    (integersResidue_surjective ℓ E.1) ⟨φ, ker_integersResidue_le ℓ E φ⟩
    ((shrinkRingEquiv.{0, u} ℓ E.1).symm x)

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated f] [HasCompactification f]

local instance : Fact (ringChar (AlgebraicClosure k)).Prime :=
  ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩

local instance : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
  ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩

private abbrev geometricStructureMap :
    Over.mk f.geometricFiberToAlgebraicClosure ⟶ point (AlgebraicClosure k) :=
  Over.homMk f.geometricFiberToAlgebraicClosure (Category.comp_id _)

local instance : LocallyOfFiniteType (Over.mk f.geometricFiberToAlgebraicClosure).hom :=
  inferInstanceAs (LocallyOfFiniteType f.geometricFiberToAlgebraicClosure)

local instance : QuasiCompact (Over.mk f.geometricFiberToAlgebraicClosure).hom :=
  inferInstanceAs (QuasiCompact f.geometricFiberToAlgebraicClosure)

local instance : IsSeparated (Over.mk f.geometricFiberToAlgebraicClosure).hom :=
  inferInstanceAs (IsSeparated (pullback.snd f (Scheme.specAlgebraicClosure k).hom))

local notation "X" => f.geometricFiber
local notation "A" => ModuleCat (κ X)
local notation "a" => geometricStructureMap f
local notation "S" => PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 a

/-- A free model of the integral compactly supported point complex computes geometric torsion
compactly supported cohomology after termwise extension of scalars. -/
def GeometricCompactResidueModelStatement : Prop :=
  ∀ (T : Dᵇc(X)⟦O⟧) (B : DerivedCategory.Plus (Sheaf (X).smallEtaleTopology A))
    (P : CochainComplex (ModuleCat.{u + 1} (R X)) ℤ) (φ : integers ℓ E.1 →+* Λ)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)),
    (∀ i : ℤ, Module.Free (R X) (P.X i)) →
    (DerivedCategory.Q.obj P ≅ (pointFiberFunctorIntegral ℓ (AlgebraicClosure k) E).obj ((S).obj T)) →
    ((derivedReduction X ℓ E.1).obj T.obj ≅ D(ν^*(X)[A]).obj B.obj) →
    ((Etale.sheafExtendScalars (integralResidueCoefficientMap ℓ E φ) X).leftDerivedFunctor.obj B.obj ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G)) →
    ∀ i : ℤ, Nonempty (torsionCompactCohomology Λ f G i ≅
      ((moduleExtension (φ.comp (shrinkRingEquiv ℓ E.1).symm.toRingHom)).mapHomologicalComplex
        (.up ℤ) |>.obj P).homology i)

set_option maxHeartbeats 1600000 in
theorem nonempty_geometricCompactResidueModelIso :
    GeometricCompactResidueModelStatement ℓ E f (Λ := Λ) := by
  intro T B P φ G hP eP eB eG i
  let x := Over.mk f.geometricFiberToAlgebraicClosure
  let ρ := integralResidueCoefficientMap ℓ E φ
  let F := moduleExtension ρ
  let : F.Additive := ModuleCat.extendScalars_additive_succ.{u} ρ
  let : PreservesFiniteLimits F := DerivedCategory.fieldExtendScalarsLimits.{u + 1} ρ
  let : PreservesFiniteColimits F := by
    let : PreservesColimits F := DerivedCategory.fieldExtendScalarsColimits.{u + 1} ρ
    infer_instance
  let K := ((S).obj T).obj
  let P₀ := ((moduleExtension (q X)).mapHomologicalComplex (.up ℤ)).obj P
  let C₀ := (Etale.compactlySupportedGlobalSections A (a).left).obj B.obj
  obtain ⟨eC⟩ := nonempty_integralCompactResidueComparison ℓ E (AlgebraicClosure k)
    x a T B eB
  obtain ⟨eH⟩ := nonempty_pointResidueCohomologyModelIso ℓ E (AlgebraicClosure k) K P hP eP i
  let H := DerivedCategory.homologyFunctor A i
  let H' := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) i
  let extIso := etaleCompactSupportExtensionIso ρ (a).left B.obj
  let eExt := (Etale.compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) (a).left).mapIso eG
  let eHom := (F.mapDerivedCategoryHomologyFunctorIso i).app C₀
  have hρ := integralResidueCoefficientMap_comp ℓ E φ
  let eComp := (ModuleCat.extendScalarsComp.{u + 1, u + 1} (q X) ρ).symm
  let eScalar := Functor.mapHomologicalComplexCompIso
    (eComp ≪≫ eqToIso (congrArg (fun σ ↦ moduleExtension σ) hρ)) (.up ℤ)
  let eComplexHomology :=
    F.mapIso ((DerivedCategory.homologyFunctorFactors A i).app P₀).symm ≪≫
      (F.mapDerivedCategoryHomologyFunctorIso i).app (DerivedCategory.Q.obj P₀) ≪≫
      H'.mapIso (F.mapDerivedCategoryFactors.app P₀) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u + 1} Λ) i).app
        ((F.mapHomologicalComplex (.up ℤ)).obj P₀)
  exact ⟨(H'.mapIso (extIso ≪≫ eExt)).symm ≪≫ eHom.symm ≪≫
    F.mapIso ((H.mapIso eC).symm ≪≫ eH) ≪≫ eComplexHomology ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) i).mapIso (eScalar.app P)⟩

/-- The two cohomology modules in the geometric residue comparison have the same finrank. -/
theorem finrank_geometricCompactResidueModel
    (T : Dᵇc(X)⟦O⟧) (B : DerivedCategory.Plus (Sheaf (X).smallEtaleTopology A))
    (P : CochainComplex (ModuleCat.{u + 1} (R X)) ℤ) (φ : integers ℓ E.1 →+* Λ)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (hP : ∀ i : ℤ, Module.Free (R X) (P.X i))
    (eP : DerivedCategory.Q.obj P ≅
      (pointFiberFunctorIntegral ℓ (AlgebraicClosure k) E).obj ((S).obj T))
    (eB : (derivedReduction X ℓ E.1).obj T.obj ≅ D(ν^*(X)[A]).obj B.obj)
    (eG : (Etale.sheafExtendScalars (integralResidueCoefficientMap ℓ E φ) X).leftDerivedFunctor.obj
      B.obj ≅ (DerivedCategory.singleFunctor _ 0).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G)) (i : ℤ) :
    Module.finrank Λ (torsionCompactCohomology Λ f G i) =
      Module.finrank Λ
        ((((moduleExtension (φ.comp (shrinkRingEquiv ℓ E.1).symm.toRingHom)).mapHomologicalComplex
          (.up ℤ)).obj P).homology i) := by
  obtain ⟨e⟩ := nonempty_geometricCompactResidueModelIso ℓ E f T B P φ G hP eP eB eG i
  exact e.toLinearEquiv.finrank_eq

end Residue

end Langlands.Henniart.Laumon
