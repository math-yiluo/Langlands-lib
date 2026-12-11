import Langlands.Cohomology.AnalyticGlobalSpectralSequence.Statement
import Langlands.Sheaf.Equivariant.SemilinearEtaleSmoothAbelian
import Langlands.Sheaf.Equivariant.TwistedRepComparison
import Langlands.Sheaf.Equivariant.VaryingFieldEtaleCohomology
import Mathlib.Topology.Compactness.Paracompact

/-! # Semilinear étale global cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w wRep wMod

namespace Langlands.Cohomology.SemilinearEtaleGlobalComparison

open AnalyticGlobalComposite AnalyticGlobalSpectralSequence

variable {G : Type z} [Group G] [TopologicalSpace G]
  (Y : SemilinearGSpace.{u, v} G) (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "X₀" => Y.obj.V
local notation "ρY" => Y.obj.ρAut
local notation "J₀" => varyingFieldEtaleTopology X₀
local notation "Jt" => twistedTopology ρY J₀
local notation "D" => TwistedOver varyingFieldEtale ρY
set_option hygiene false in
local notation "S" => SemilinearEtaleGSheaf.{u, v, z, w} ρY R
set_option hygiene false in
local notation "ιS" => semilinearEtaleGSheafInclusion.{u, v, z, w} ρY R
set_option hygiene false in
local notation "SR" => SmoothRep.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R G
set_option hygiene false in
local notation "RepR" => Rep.{max (u + 1) (v + 1) z w} R G

private theorem ordinaryHasSheafify : HasSheafify J₀ M :=
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldEtaleSite X₀)
  hasSheafifyEssentiallySmallSite J₀ M

private theorem ordinaryEnoughInjectives : EnoughInjectives (Sheaf J₀ M) :=
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldEtaleSite X₀)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} (VaryingFieldEtaleSite X₀) :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), max z w} _⟩
  haveI : ∀ U : (VaryingFieldEtaleSite X₀)ᵒᵖ, HasLimitsOfShape (StructuredArrow U
      (equivSmallModel.{max (u + 1) (v + 1) z w} (VaryingFieldEtaleSite X₀)).inverse.op) M :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w} _ _
  haveI := ordinaryHasSheafify.{u, v, z, w} Y R
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max (u + 1) (v + 1) z w} J₀ M
  IsGrothendieckAbelian.enoughInjectives

private theorem twistedHasSheafify : HasSheafify Jt M :=
  semilinearTwisted_hasSheafify.{u, v, z, w} ρY R varyingFieldEtale Jt

private theorem twistedEnoughInjectives : EnoughInjectives (Sheaf Jt M) :=
  haveI := essentiallySmallSelf.{w} D
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} D :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  haveI : ∀ U : Dᵒᵖ, HasLimitsOfShape (StructuredArrow U
      (equivSmallModel.{max (u + 1) (v + 1) z w} D).inverse.op) M :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w} _ _
  haveI := twistedHasSheafify.{u, v, z, w} Y R
  haveI := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max (u + 1) (v + 1) z w} Jt M
  IsGrothendieckAbelian.enoughInjectives

private theorem restrictionHasPointwiseRightKanExtension
    (F : (VaryingFieldEtaleSite X₀)ᵒᵖ ⥤ M) :
    (ι varyingFieldEtale ρY).op.HasPointwiseRightKanExtension F := fun U =>
  haveI := essentiallySmallSelf.{max z w} (VaryingFieldEtaleSite X₀)
  haveI : LocallySmall.{max (u + 1) (v + 1) z w} D :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1) z, w} _⟩
  haveI := hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w}
    (StructuredArrow U (ι varyingFieldEtale ρY).op) M
  inferInstance

/-- Ordinary étale cohomology of the restriction with its abstract action. -/
def restrictedCohomologyRep (q : ℕ) : S ⥤ RepR :=
  haveI : Small.{max (u + 1) (v + 1) z w} G := small_lift.{z, max (u + 1) (v + 1) w} _
  ιS ⋙ varyingFieldEtaleCohomologyRep.{u, v, z, max z w} X₀ ρY R q

/-- Forgetting the action gives ordinary étale cohomology of the restriction. -/
def restrictedCohomologyForgetIso (q : ℕ) :
    haveI : Small.{max (u + 1) (v + 1) z w} G := small_lift.{z, max (u + 1) (v + 1) w} _
    restrictedCohomologyRep.{u, v, z, w} Y R q ⋙ forget₂ RepR M ≅
      ιS ⋙ varyingFieldEtaleRestrictionCohomology.{u, v, z, max z w} X₀ ρY R q :=
  haveI : Small.{max (u + 1) (v + 1) z w} G := small_lift.{z, max (u + 1) (v + 1) w} _
  Functor.isoWhiskerLeft ιS (varyingFieldEtaleCohomologyForgetIso X₀ ρY R q)

variable [IsTopologicalGroup G]
  [refinements : (semilinearCompactLiftSystem Y.obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology Y.obj.ρAut)]
  (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement Y.obj.V)
  (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} Y.obj.ρAut R)
  [EnoughInjectives (SemilinearEtaleGSheaf.{u, v, z, w} Y.obj.ρAut R)]

/-- Right derived smooth global sections on the étale site. -/
def smoothCohomology (q : ℕ) : S ⥤ SR :=
  haveI := twistedHasSheafify.{u, v, z, w} Y R
  letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
  haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
  exactGlobalDerived J₀ R ιS q

/-- The comparison of global cohomology retaining the group action. -/
def globalRepComparison (q : ℕ) :
    haveI := twistedHasSheafify.{u, v, z, w} Y R
    letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
    haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
    exactGlobalDerived J₀ R ιS q ⋙ SmoothRep.toRep ⟶ restrictedCohomologyRep.{u, v, z, w} Y R q :=
  haveI := twistedHasSheafify.{u, v, z, w} Y R
  haveI := twistedEnoughInjectives.{u, v, z, w} Y R
  letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
  haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
  haveI := semilinearEtaleGSheafInclusion_preservesFiniteColimits.{u, v, z, w} ρY R hμ h
  exactGlobalRepComparison J₀ R ιS q

/-- The canonical comparison of bounded below global-section complexes. -/
def globalDerivedComparison [HasDerivedCategory.{wRep} SR] [HasDerivedCategory.{wMod} M] :
    haveI := ordinaryHasSheafify.{u, v, z, w} Y R
    haveI := ordinaryEnoughInjectives.{u, v, z, w} Y R
    haveI := twistedHasSheafify.{u, v, z, w} Y R
    letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
    haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
    letI := HasDerivedCategory.standard S
    letI := HasDerivedCategory.standard (Sheaf J₀ M)
    (exactGlobalComplex J₀ R ιS ⋙ DerivedCategory.Plus.ι) ⋙
        (smoothForget R G).mapDerivedCategory ⟶
      exactRestriction J₀ R ιS ⋙
        (sheafSectionsComplex J₀ R (base varyingFieldEtale ρY).obj ⋙ DerivedCategory.Plus.ι) :=
  haveI := ordinaryHasSheafify.{u, v, z, w} Y R
  haveI := ordinaryEnoughInjectives.{u, v, z, w} Y R
  haveI := twistedHasSheafify.{u, v, z, w} Y R
  haveI := restrictionHasPointwiseRightKanExtension.{u, v, z, w} Y R
  letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
  haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
  haveI := semilinearEtaleGSheafInclusion_preservesFiniteColimits.{u, v, z, w} ρY R hμ h
  letI := HasDerivedCategory.standard S
  letI := HasDerivedCategory.standard (Sheaf J₀ M)
  exactGlobalComplexComparison J₀ R ιS

/-- Berkovich, Theorem 1.6.1(i). The right derived functors of ordinary
sections after restriction compute ordinary étale cohomology on a
paracompact base. -/
def SemilinearEtaleParacompactGlobalComparisonStatement : Prop :=
  have := ‹IsTopologicalGroup G›;
  ParacompactSpace (underlyingSpaceFunctor.obj X₀) →
    haveI := ordinaryHasSheafify.{u, v, z, w} Y R
    haveI := ordinaryEnoughInjectives.{u, v, z, w} Y R
    haveI := twistedHasSheafify.{u, v, z, w} Y R
    haveI := restrictionHasPointwiseRightKanExtension.{u, v, z, w} Y R
    letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
    haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
    haveI := semilinearEtaleGSheafInclusion_preservesFiniteColimits.{u, v, z, w} ρY R hμ h
    ∀ q : ℕ, IsIso (ExactBaseChange.compComparisonNatTrans
      (exactRestriction J₀ R ιS) (sheafSectionsModule J₀ R (base varyingFieldEtale ρY).obj) q)

/-- The compact étale spectral sequence with second page the smooth group
cohomology of ordinary étale cohomology. -/
def SemilinearEtaleCompactGlobalSpectralSequenceStatement : Prop :=
  CompactSpace (underlyingSpaceFunctor.obj X₀) →
  ∀ [HasDerivedCategory.{wRep} SR] (F : S),
    haveI := twistedHasSheafify.{u, v, z, w} Y R
    letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρY R hμ h
    haveI := semilinearEtaleGSheafInclusion_preservesFiniteLimits.{u, v, z, w} ρY R hμ h
    letI : HasExt.{wRep} SR := hasExt_of_hasDerivedCategory _
    letI := HasDerivedCategory.standard S
    let C := DerivedCategory.Plus.ι.obj ((exactGlobalComplex J₀ R ιS).obj F)
    let A := trivialSmoothRep R G
    ∃ hs : ∀ q : ℕ, IsSmooth ((restrictedCohomologyRep.{u, v, z, w} Y R q).obj F).ρ,
      (∀ p q : ℕ, Nonempty (((spectralSequence C A).page 2).X ((p : ℤ), (q : ℤ)) ≃+
        Abelian.Ext.{wRep} A
          (SmoothRep.of ((restrictedCohomologyRep.{u, v, z, w} Y R q).obj F).ρ (hs q)) p)) ∧
      FirstQuadrantAbutmentStatement C A
        (fun n => AddCommGrpCat.of ((exactInvariantGlobalDerived J₀ R ιS n).obj F))

/-- Berkovich, Theorem 1.6.1(ii), for the étale site of a compact Hausdorff
space with a continuous semilinear action. -/
def SemilinearEtaleCompactGlobalComparisonStatement : Prop :=
  (CompactSpace (underlyingSpaceFunctor.obj X₀) →
    (∀ q : ℕ, IsIso (globalRepComparison.{u, v, z, w} Y R hμ h q)) ∧
    (∀ [HasDerivedCategory.{wRep} SR] [HasDerivedCategory.{wMod} M],
      IsIso (globalDerivedComparison.{u, v, z, w, wRep, wMod} Y R hμ h))) ∧
    SemilinearEtaleCompactGlobalSpectralSequenceStatement.{u, v, z, w, wRep} Y R hμ h

end Langlands.Cohomology.SemilinearEtaleGlobalComparison
