import Langlands.Geometry.Analytic.SemilinearCompactProbeSheaves
import Langlands.Geometry.Analytic.SemilinearAnalyticContinuity
import Langlands.Cohomology.AnalyticGlobalSpectralSequence.Statement
import Langlands.Sheaf.Equivariant.TwistedRepComparison
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Compactness.Paracompact

/-! # Semilinear quasi-étale global cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic
open Langlands.Analytic.SpaceOverField
open Langlands.Analytic.SaturatedAtlasPresentation (etale_of_isIso)
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver

universe u v z w wRep wMod uSite vSite wCoeff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison

open AnalyticGlobalComposite AnalyticGlobalSpectralSequence

local instance : (varyingFieldQuasiEtale.{u, v}).ContainsIdentities where
  id_mem X := by
    have hid : fixedFieldMap (K := X.field) (𝟙 X.space) = 𝟙 X := by
      change (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op X.field)).map
        (𝟙 X.space) = 𝟙 X
      exact (Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor
        (op X.field)).map_id X.space
    rw [← hid]
    exact varyingFieldEtale_le_quasiEtale _ (varyingFieldEtale_fixedFieldMap _ (etale_of_isIso _))

variable {X : SpaceOverField.{u, v}} {G : Type z} [Group G] (ρ : G →* Aut X)
  (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "J₀" => varyingFieldQuasiEtaleTopology X
local notation "Jt" => twistedTopology ρ J₀
local notation "D" => TwistedOver varyingFieldQuasiEtale ρ
local notation "Lift" => semilinearCompactLiftSystem ρ

private theorem moduleSheaf_enoughInjectives {C : Type uSite} [Category.{vSite} C]
    (R₀ : Type wCoeff) [CommRing R₀] [EssentiallySmall.{wCoeff} C]
    [LocallySmall.{wCoeff} C] (K : GrothendieckTopology C) :
    EnoughInjectives (Sheaf K (ModuleCat.{wCoeff} R₀)) :=
  haveI : ∀ Y : Cᵒᵖ, HasLimitsOfShape (StructuredArrow Y
      (equivSmallModel.{wCoeff} C).inverse.op) (ModuleCat.{wCoeff} R₀) :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{wCoeff} _ _
  haveI := hasSheafifyEssentiallySmallSite K (ModuleCat.{wCoeff} R₀)
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{wCoeff} K (ModuleCat.{wCoeff} R₀)
  IsGrothendieckAbelian.enoughInjectives

private theorem ordinaryHasSheafify
    (R₀ : Type (max (u + 1) (v + 1) wCoeff)) [CommRing R₀] :
    HasSheafify J₀ (ModuleCat.{max (u + 1) (v + 1) wCoeff} R₀) :=
  haveI := essentiallySmallSelf.{wCoeff} (VaryingFieldQuasiEtaleSite X)
  hasSheafifyEssentiallySmallSite J₀ _

private theorem twistedHasSheafify : HasSheafify Jt M :=
  haveI := essentiallySmallSelf.{w} D
  hasSheafifyEssentiallySmallSite Jt M

private theorem ordinaryEnoughInjectives
    (R₀ : Type (max (u + 1) (v + 1) wCoeff)) [CommRing R₀] :
    EnoughInjectives (Sheaf J₀ (ModuleCat.{max (u + 1) (v + 1) wCoeff} R₀)) :=
  haveI := essentiallySmallSelf.{wCoeff} (VaryingFieldQuasiEtaleSite X)
  haveI : LocallySmall.{max (u + 1) (v + 1) wCoeff} (VaryingFieldQuasiEtaleSite X) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), wCoeff} _⟩
  moduleSheaf_enoughInjectives R₀ J₀

private theorem twistedEnoughInjectives : EnoughInjectives (Sheaf Jt M) :=
  haveI := essentiallySmallSelf.{w} D
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} D :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  moduleSheaf_enoughInjectives R Jt

private theorem restrictionHasPointwiseRightKanExtension
    (F : (VaryingFieldQuasiEtaleSite X)ᵒᵖ ⥤ M) :
    (ι varyingFieldQuasiEtale ρ).op.HasPointwiseRightKanExtension F := fun Y =>
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldQuasiEtaleSite X)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} D :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w}
    (StructuredArrow Y (ι varyingFieldQuasiEtale ρ).op) M
  inferInstance

variable [TopologicalSpace G] [IsTopologicalGroup G]

local notation "S" => (Lift).DiscreteSheaf M Jt
local notation "ιS" => (Lift).discreteSheafInclusion M Jt
set_option hygiene false in
local notation "SR" => SmoothRep.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G
set_option hygiene false in
local notation "RepR" => Rep.{max (u + 1) (v + 1) z w} R G

/-- The cohomology representation of the ordinary restriction, before
asserting smoothness. The twists retain the actual action on cohomology. -/
def restrictedCohomologyRep (q : ℕ) : S ⥤ RepR :=
  haveI := twistedHasSheafify.{u, v, z, w} ρ R
  haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
  ιS ⋙ sheafGlobalRepDerived J₀ R q

/-- The ordinary quasi-étale cohomology of the restriction is the underlying
module of `restrictedCohomologyRep`. -/
def restrictedCohomologyForgetIso (q : ℕ) :
    haveI := ordinaryHasSheafify.{u, v, max z w} (X := X) R
    haveI := ordinaryEnoughInjectives.{u, v, max z w} (X := X) R
    restrictedCohomologyRep.{u, v, z, w} ρ R q ⋙ forget₂ RepR M ≅
      ιS ⋙ restriction ρ J₀ M ⋙ sectionsDerived J₀ R (base varyingFieldQuasiEtale ρ).obj q :=
  haveI := ordinaryHasSheafify.{u, v, max z w} (X := X) R
  haveI := ordinaryEnoughInjectives.{u, v, max z w} (X := X) R
  haveI := twistedHasSheafify.{u, v, z, w} ρ R
  haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
  haveI := restrictionHasPointwiseRightKanExtension.{u, v, z, w} ρ R
  haveI : Small.{max (u + 1) (v + 1) z w} G :=
    small_lift.{z, max (u + 1) (v + 1) w, z} _
  haveI := discrete_hasColimitsOfShape.{max (u + 1) (v + 1) z w} (G := G) R
  haveI := discrete_hasExactColimitsOfShape.{max (u + 1) (v + 1) z w} (G := G) R
  Functor.isoWhiskerLeft ιS (restrictionGlobalCohomologyIso J₀ R q)

variable [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
  (twistedTopology ρ (varyingFieldQuasiEtaleTopology X))]
include refinements

private abbrev smoothSheafAbelian : Abelian S :=
  @discreteSheaf_abelian D inferInstance G inferInstance inferInstance R inferInstance
    Lift Jt refinements (twistedHasSheafify.{u, v, z, w} ρ R)

omit [IsTopologicalGroup G] in
private theorem smoothSheafEnoughInjectives : EnoughInjectives S :=
  @discreteSheaf_enoughInjectives D inferInstance G inferInstance inferInstance R inferInstance
    Lift Jt refinements (twistedHasSheafify.{u, v, z, w} ρ R)
    (twistedEnoughInjectives.{u, v, z, w} ρ R)

/-- Right derived smooth global sections on the quasi-étale site. -/
def smoothCohomology (q : ℕ) : S ⥤ SR :=
  haveI := twistedHasSheafify.{u, v, z, w} ρ R
  letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
  letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
  exactGlobalDerived J₀ R ιS q

/-- The canonical global comparison with the action retained. -/
def globalRepComparison (q : ℕ) :
    haveI := twistedHasSheafify.{u, v, z, w} ρ R
    haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
    letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
    letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
    exactGlobalDerived J₀ R ιS q ⋙ SmoothRep.toRep ⟶ restrictedCohomologyRep.{u, v, z, w} ρ R q :=
  haveI := twistedHasSheafify.{u, v, z, w} ρ R
  haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
  letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
  letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
  exactGlobalRepComparison J₀ R ιS q

/-- The canonical comparison of bounded below complexes of global sections
after forgetting the smooth action on the source. -/
def globalDerivedComparison [HasDerivedCategory.{wRep} SR] [HasDerivedCategory.{wMod} M] :
    haveI := ordinaryHasSheafify.{u, v, max z w} (X := X) R
    haveI := ordinaryEnoughInjectives.{u, v, max z w} (X := X) R
    haveI := twistedHasSheafify.{u, v, z, w} ρ R
    letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
    letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
    letI := HasDerivedCategory.standard S
    letI := HasDerivedCategory.standard (Sheaf J₀ M)
    (exactGlobalComplex J₀ R ιS ⋙ DerivedCategory.Plus.ι) ⋙
        (smoothForget R G).mapDerivedCategory ⟶
      exactRestriction J₀ R ιS ⋙
        (sheafSectionsComplex J₀ R (base varyingFieldQuasiEtale ρ).obj ⋙ DerivedCategory.Plus.ι) :=
  haveI := ordinaryHasSheafify.{u, v, max z w} (X := X) R
  haveI := ordinaryEnoughInjectives.{u, v, max z w} (X := X) R
  haveI := twistedHasSheafify.{u, v, z, w} ρ R
  haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
  haveI := restrictionHasPointwiseRightKanExtension.{u, v, z, w} ρ R
  letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
  letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
  letI := HasDerivedCategory.standard S
  letI := HasDerivedCategory.standard (Sheaf J₀ M)
  exactGlobalComplexComparison J₀ R ιS

/-- Form of Berkovich, Theorem 1.6.1(i), for the twisted compact-probe model. The
right derived functors of ordinary sections after restriction compute the model's
ordinary quasi-étale cohomology on a paracompact Hausdorff base. -/
def SemilinearQuasiEtaleParacompactGlobalComparisonStatement : Prop :=
  have := ‹IsTopologicalGroup G›;
  T2Space (underlyingSpaceFunctor.obj X) → ParacompactSpace (underlyingSpaceFunctor.obj X) →
  IsContinuousSemilinearAction ρ →
    haveI := ordinaryHasSheafify.{u, v, max z w} (X := X) R
    haveI := ordinaryEnoughInjectives.{u, v, max z w} (X := X) R
    haveI := twistedHasSheafify.{u, v, z, w} ρ R
    haveI := restrictionHasPointwiseRightKanExtension.{u, v, z, w} ρ R
    letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
    letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
    ∀ q : ℕ, IsIso (ExactBaseChange.compComparisonNatTrans (exactRestriction J₀ R ιS)
      (sheafSectionsModule J₀ R (base varyingFieldQuasiEtale ρ).obj) q)

/-- The spectral sequence of Theorem 1.6.1(ii) for the twisted compact-probe model,
with the smooth group cohomology of the actual restriction action on its second
page. -/
def SemilinearQuasiEtaleCompactGlobalSpectralSequenceStatement : Prop :=
  IsCompactHausdorff X → IsContinuousSemilinearAction ρ →
  ∀ [HasDerivedCategory.{wRep} SR] (F : S),
    haveI := twistedHasSheafify.{u, v, z, w} ρ R
    haveI := twistedEnoughInjectives.{u, v, z, w} ρ R
    letI : Abelian S := smoothSheafAbelian.{u, v, z, w} ρ R
    letI : EnoughInjectives S := smoothSheafEnoughInjectives.{u, v, z, w} ρ R
    letI : HasExt.{wRep} SR := hasExt_of_hasDerivedCategory _
    letI := HasDerivedCategory.standard S
    let C := DerivedCategory.Plus.ι.obj ((exactGlobalComplex J₀ R ιS).obj F)
    let A := trivialSmoothRep R G
    ∃ hs : ∀ q : ℕ, IsSmooth ((restrictedCohomologyRep.{u, v, z, w} ρ R q).obj F).ρ,
      (∀ p q : ℕ, Nonempty (((spectralSequence C A).page 2).X ((p : ℤ), (q : ℤ)) ≃+
        Abelian.Ext.{wRep} A
          (SmoothRep.of ((restrictedCohomologyRep.{u, v, z, w} ρ R q).obj F).ρ (hs q)) p)) ∧
      FirstQuadrantAbutmentStatement C A
        (fun n => AddCommGrpCat.of ((exactInvariantGlobalDerived J₀ R ιS n).obj F))

/-- Form of Berkovich, Theorem 1.6.1(ii), for the twisted compact-probe model of
quasi-étale module sheaves with continuous semilinear actions on a compact
Hausdorff space. -/
def SemilinearQuasiEtaleCompactGlobalComparisonStatement : Prop :=
  (IsCompactHausdorff X → IsContinuousSemilinearAction ρ →
    (∀ q : ℕ, IsIso (globalRepComparison.{u, v, z, w} ρ R q)) ∧
    (∀ [HasDerivedCategory.{wRep} SR] [HasDerivedCategory.{wMod} M],
      IsIso (globalDerivedComparison.{u, v, z, w, wRep, wMod} ρ R))) ∧
    SemilinearQuasiEtaleCompactGlobalSpectralSequenceStatement.{u, v, z, w, wRep} ρ R

end Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
