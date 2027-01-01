import Langlands.Geometry.Perverse.DescentTensorSheaf
import WeilConjectures.WeilSheaf.Native.NativePullTensor
import WeilConjectures.WeilSheaf.Native.NativeCondensedRealizationTensorModels
import WeilConjectures.WeilSheaf.CondensedModelBaseChange
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Shift

/-! # Deriving the tensor comparison for geometric descent -/

noncomputable section
universe u v
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace Langlands.Geometry.Perverse.WeightAmplification

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]
  [HasDerivedCategory.{v} A] [Abelian.HasFunctorialFlatResolution A]
local instance : HasColimitsOfSize.{0, 0} A := hasColimitsOfSizeShrink A
local notation "W" => HomologicalComplex.quasiIso A (ComplexShape.up ℤ)

private def flatModel (P T : CochainComplex A ℤ) (hP : (W).kFlat P) (_ : (W).kFlat T) :
    (Functor.uncurry.obj (curriedTensor _)).obj (DerivedCategory.Q.obj P, DerivedCategory.Q.obj T) ≅
      DerivedCategory.Q.obj (((curriedTensor _).map₂CochainComplex.obj P).obj T) :=
  have := DerivedCategory.isIso_μ_Q_of_kFlat P T ((HomotopyCategory.kFlat_quotient_obj_iff _).2 hP)
  asIso (Functor.LaxMonoidal.μ DerivedCategory.Q P T)

private lemma flatModel_naturality (P P' T T' : CochainComplex A ℤ)
    (hP : (W).kFlat P) (hP' : (W).kFlat P') (hT : (W).kFlat T) (hT' : (W).kFlat T')
    (f : P ⟶ P') (g : T ⟶ T') :
    (Functor.uncurry.obj (curriedTensor _)).map
        (Prod.mkHom (DerivedCategory.Q.map f) (DerivedCategory.Q.map g)) ≫
        (flatModel P' T' hP' hT').hom =
      (flatModel P T hP hT).hom ≫ DerivedCategory.Q.map
        ((((curriedTensor _).map₂CochainComplex).map f).app T ≫
          (((curriedTensor _).map₂CochainComplex).obj P').map g) := by
  have h := Functor.LaxMonoidal.μ_natural DerivedCategory.Q f g
  rw [MonoidalCategory.tensorHom_def] at h
  rw [NativeRestrictionDescentProof.map₂CochainComplex_map_comp_map]
  exact h

private lemma flatLocalization :
    ((W).kFlat.ι ⋙ DerivedCategory.Q).IsLocalization ((W).inverseImage (W).kFlat.ι) :=
  inferInstanceAs (((W).localizerMorphismKFlat.functor ⋙ DerivedCategory.Q).IsLocalization
    (W).WKFlat)
end

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
open ProEtale ProEtale.CondensedRing ProEtaleWeilSheaf
set_option maxHeartbeats 80000
variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "π" => (X ↘ Spec (CommRingCat.of k))
local notation "D" => geometricFiberWeilLowerStar Λ π
local notation "E" => condensedEquivalence k ℓ X
local notation "R" => (D) ⋙ Equivalence.inverse E
local notation "𝒜" => CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X)

local instance (priority := 20000) descentHasDerived : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

omit [Fact (ringChar k ≠ ℓ)] in
private lemma preservesFibreColimits : PreservesColimitsOfSize.{0, 0} D := by
  have : PreservesColimitsOfSize.{0, 0} ((D) ⋙ Endofunctor.IsoAlgebra.forget _) :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} (CondensedRing.upperStar Λ (π).geometricFiberProj))
  exact preservesColimits_of_reflects_of_preserves _ (Endofunctor.IsoAlgebra.forget _)

def realFunctor : 𝒜 ⥤ ProEtaleWeilSheaf k ℓ X := R
local instance : (realFunctor k ℓ X).Additive := inferInstanceAs (R).Additive
local instance : PreservesFiniteLimits (realFunctor k ℓ X) := inferInstanceAs (PreservesFiniteLimits (R))
local instance : PreservesFiniteColimits (realFunctor k ℓ X) := inferInstanceAs (PreservesFiniteColimits (R))
local instance : PreservesColimitsOfSize.{0, 0} (realFunctor k ℓ X) := by
  have := preservesFibreColimits k ℓ X
  exact inferInstanceAs (PreservesColimitsOfSize.{0, 0} (R))

private lemma flatDescent (P : CochainComplex 𝒜 ℤ) (h : (HomologicalComplex.quasiIso _ (.up ℤ)).kFlat P) :
    NativeIsKFlat k ℓ X (((realFunctor k ℓ X).mapHomologicalComplex (.up ℤ)).obj P) := by
  let e : realFunctor k ℓ X ⋙ (E).functor ≅ D := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D (E).counitIso ≪≫ Functor.rightUnitor _
  let G := CondensedRing.upperStar Λ (π).geometricFiberProj
  let b : realFunctor k ℓ X ⋙ condensedRealization k ℓ X ≅ G :=
    Functor.isoWhiskerRight e (Endofunctor.IsoAlgebra.forget _)
  apply nativeIsKFlat_of_kFlat_condensedRealization
  exact ObjectProperty.prop_of_iso _ ((Functor.mapHomologicalComplexCompIso b (.up ℤ)).app P).symm
    (CondensedRing.kFlat_upperStar_mapHomologicalComplex_obj Λ (π).geometricFiberProj h)

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))]

attribute [local instance 0] ModuleCat.isGrothendieckAbelian_of_commRing
private def totalDescentTensor :
    Functor.uncurry.obj (curriedTensor (𝒜)).map₂CochainComplex ⋙ (realFunctor k ℓ X).mapHomologicalComplex (.up ℤ) ≅
      ((realFunctor k ℓ X).mapHomologicalComplex (.up ℤ)).prod ((realFunctor k ℓ X).mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj (nativeTensorTotal k ℓ X) := by
  exact Functor.uncurryMap₂CochainComplexIso (realFunctor k ℓ X) (nativeTensorBifunctor k ℓ X).flip
    (curriedTensor (𝒜)) (sheafDescentTensor k ℓ X)

section
variable {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B]
  [IsGrothendieckAbelian.{u + 1} B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalClosed B] [BraidedCategory B] [HasDerivedCategory.{u + 1} B]
  [Abelian.HasFunctorialFlatResolution B]
local instance : HasColimitsOfSize.{0, 0} B := hasColimitsOfSizeShrink B

private def deriveComparison (F : B ⥤ ProEtaleWeilSheaf k ℓ X) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ P, (HomologicalComplex.quasiIso B (.up ℤ)).kFlat P →
      NativeIsKFlat k ℓ X ((F.mapHomologicalComplex (.up ℤ)).obj P))
    (t : Functor.uncurry.obj (curriedTensor B).map₂CochainComplex ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      (F.mapHomologicalComplex (.up ℤ)).prod (F.mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj (nativeTensorTotal k ℓ X)) :
    Functor.uncurry.obj (curriedTensor _) ⋙ F.mapDerivedCategory ≅
      F.mapDerivedCategory.prod F.mapDerivedCategory ⋙ nativeDerivedTensor k ℓ X := by
  have := flatLocalization (A := B)
  exact NativeRestrictionDescentProof.restrictionDerivedOfTotal F
    (nativeTensorTotal k ℓ X) (curriedTensor B).map₂CochainComplex
    (nativeDerivedTensor k ℓ X) (Functor.uncurry.obj (curriedTensor _))
    (NativeIsKFlat k ℓ X) (HomologicalComplex.quasiIso B (.up ℤ)).kFlat
    h (nativeOpenTensorModel k ℓ X) flatModel
    (nativeOpenTensorModel_naturality k ℓ X) flatModel_naturality t
end

local notation "𝓑" => CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
private def deriveModuleComparison
    (L : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj L] [IsCommMonObj L]
    (F : (𝓑 (condensedRingObj L X)) ⥤ ProEtaleWeilSheaf k ℓ X) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ P, (HomologicalComplex.quasiIso (𝓑 (condensedRingObj L X)) (.up ℤ)).kFlat P →
      NativeIsKFlat k ℓ X ((F.mapHomologicalComplex (.up ℤ)).obj P))
    (t : Functor.uncurry.obj (curriedTensor (𝓑 (condensedRingObj L X))).map₂CochainComplex ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      (F.mapHomologicalComplex (.up ℤ)).prod (F.mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj (nativeTensorTotal k ℓ X)) :
    Functor.uncurry.obj (curriedTensor _) ⋙ F.mapDerivedCategory ≅
      F.mapDerivedCategory.prod F.mapDerivedCategory ⋙ nativeDerivedTensor k ℓ X := by
  exact deriveComparison k ℓ X F h t

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))] in
private lemma flatNormalized (P : CochainComplex 𝒜 ℤ)
    (hP : (HomologicalComplex.quasiIso _ (.up ℤ)).kFlat P) :
    NativeIsKFlat k ℓ X (((realFunctor k ℓ X).mapHomologicalComplex (.up ℤ)).obj P) := by
  have h := flatDescent k ℓ X
  generalize ModuleCat.isGrothendieckAbelian_of_commRing (ULift.{u + 1} (PadicAlgCl ℓ)) = p at h
  obtain rfl : p = instIsGrothendieckAbelianModuleCat (ULift.{u + 1} (PadicAlgCl ℓ)) :=
    Subsingleton.elim _ _
  exact h P hP

private def padicFunctor (F : 𝒜 ⥤ ProEtaleWeilSheaf k ℓ X)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :=
  deriveModuleComparison k ℓ X Λ F

def derivedDescentTensor :=
  padicFunctor k ℓ X (realFunctor k ℓ X) (flatNormalized k ℓ X) (totalDescentTensor k ℓ X)

end Langlands.Geometry.Perverse.WeightAmplification
