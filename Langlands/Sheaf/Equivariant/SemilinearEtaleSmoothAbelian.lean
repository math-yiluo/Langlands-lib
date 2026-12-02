import Langlands.Sheaf.Equivariant.SemilinearEtaleToposComparison.Statement
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Abelian smooth étale sheaves for semilinear actions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic
open Langlands.Sheaf (HasImagePullbacks)
open Langlands.Sheaf.Equivariant
open Langlands.Sheaf.Equivariant.Analytic (OpenQuotientsSmall)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v z w

namespace Langlands.Analytic.SpaceOverField

section Abelian

variable {X : SpaceOverField.{u, v}} {G : Type z} [Group G] [TopologicalSpace G]
  (ρ : G →* Aut X) (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R
local notation "Q" => (semilinearCompactLiftSystem ρ).discreteSheafProperty M
  (varyingFieldTwistedQuasiEtaleTopology ρ)
set_option hygiene false in
local notation "E" => semilinearEtaleSmoothSheafProperty.{u, v, z, w} ρ R
set_option hygiene false in
local notation "μ" => semilinearEtaleToCompactProbeInverseImage.{u, v, z, w} ρ R

/-- The inverse image for the semilinear change of site is left exact. -/
def SemilinearEtaleToCompactProbeLeftExactStatement : Prop :=
  PreservesFiniteLimits μ

/-- The inclusion of smooth semilinear étale module sheaves. -/
abbrev semilinearEtaleGSheafInclusion :=
  (E).ι

variable [refinements : (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
  (varyingFieldTwistedQuasiEtaleTopology ρ)]
include refinements

omit refinements in
private theorem etaleSmooth_closedUnderSubobjects
    (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} ρ R) :
    (E).IsClosedUnderSubobjects :=
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldQuasiEtale
    (varyingFieldTwistedQuasiEtaleTopology ρ)
  haveI : PreservesFiniteLimits μ := h
  inferInstanceAs ((Q).inverseImage μ).IsClosedUnderSubobjects

private theorem etaleSmooth_closedUnderQuotients
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X) :
    (E).IsClosedUnderQuotients :=
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldQuasiEtale
    (varyingFieldTwistedQuasiEtaleTopology ρ)
  haveI : PreservesColimitsOfSize.{0, 0} μ :=
    (semilinearEtaleToCompactProbeAdjunction.{u, v, z, w} ρ R hμ).leftAdjoint_preservesColimits
  inferInstanceAs ((Q).inverseImage μ).IsClosedUnderQuotients

/-- Smooth semilinear étale module sheaves are abelian when change of site
is left exact and the compact probes have finite equivariant refinements. -/
abbrev semilinearEtaleGSheafAbelian
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X)
    (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} ρ R) :
    Abelian (SemilinearEtaleGSheaf.{u, v, z, w} ρ R) := by
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldEtale
    (varyingFieldTwistedEtaleTopology ρ)
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldQuasiEtale
    (varyingFieldTwistedQuasiEtaleTopology ρ)
  haveI : PreservesFiniteLimits μ := h
  haveI : (E).IsClosedUnderSubobjects :=
    etaleSmooth_closedUnderSubobjects.{u, v, z, w} ρ R h
  haveI : (E).IsClosedUnderQuotients :=
    etaleSmooth_closedUnderQuotients.{u, v, z, w} ρ R hμ
  haveI : (E).ContainsZero := inferInstanceAs ((Q).inverseImage μ).ContainsZero
  haveI : (E).IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.of_isClosedUnderLimitsOfShape fun (I : Type) =>
      inferInstanceAs (((Q).inverseImage μ).IsClosedUnderLimitsOfShape (Discrete I))
  infer_instance

/-- The smooth étale inclusion preserves finite limits. -/
theorem semilinearEtaleGSheafInclusion_preservesFiniteLimits
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X)
    (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} ρ R) :
    PreservesFiniteLimits (semilinearEtaleGSheafInclusion.{u, v, z, w} ρ R) :=
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldEtale
    (varyingFieldTwistedEtaleTopology ρ)
  letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρ R hμ h
  haveI := etaleSmooth_closedUnderSubobjects.{u, v, z, w} ρ R h
  haveI := (E).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The smooth étale inclusion preserves finite colimits. -/
theorem semilinearEtaleGSheafInclusion_preservesFiniteColimits
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X)
    (h : SemilinearEtaleToCompactProbeLeftExactStatement.{u, v, z, w} ρ R) :
    PreservesFiniteColimits (semilinearEtaleGSheafInclusion.{u, v, z, w} ρ R) :=
  haveI := semilinearTwisted_hasSheafify.{u, v, z, w} ρ R varyingFieldEtale
    (varyingFieldTwistedEtaleTopology ρ)
  letI := semilinearEtaleGSheafAbelian.{u, v, z, w} ρ R hμ h
  haveI := etaleSmooth_closedUnderQuotients.{u, v, z, w} ρ R hμ
  haveI := (E).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

end Abelian

section Injectives

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : SemilinearGSpace.{u, v} G) (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

omit [IsTopologicalGroup G] in
/-- Equivariant test sites have module sheafification in the coefficient universe. -/
theorem semilinearEquivariantSite_hasSheafify
    (P : MorphismProperty SpaceOverField.{u, v})
    (J : GrothendieckTopology (SemilinearGSpace.Over P X)) :
    HasSheafify J (ModuleCat.{max (u + 1) (v + 1) z w} R) :=
  have := essentiallySmallSelf.{w} (SemilinearGSpace.Over P X)
  hasSheafifyEssentiallySmallSite J _

omit [IsTopologicalGroup G] in
/-- Module sheaves on equivariant test sites have enough injectives. -/
theorem semilinearEquivariantSite_enoughInjectives
    (P : MorphismProperty SpaceOverField.{u, v})
    (J : GrothendieckTopology (SemilinearGSpace.Over P X)) :
    EnoughInjectives (Sheaf J (ModuleCat.{max (u + 1) (v + 1) z w} R)) := by
  let C := SemilinearGSpace.Over P X
  let A := ModuleCat.{max (u + 1) (v + 1) z w} R
  have := essentiallySmallSelf.{w} C
  have : LocallySmall.{max (u + 1) (v + 1) z w} C :=
    ⟨fun _ _ => small_lift.{max (u + 1) (v + 1), max z w} _⟩
  have : ∀ U : Cᵒᵖ, HasLimitsOfShape (StructuredArrow U
      (equivSmallModel.{max (u + 1) (v + 1) z w} C).inverse.op) A :=
    fun _ => hasLimitsOfShape_of_essentiallySmall.{max (u + 1) (v + 1) z w} _ _
  have := semilinearEquivariantSite_hasSheafify.{u, v, z, w} X R P J
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max (u + 1) (v + 1) z w} J A
  exact IsGrothendieckAbelian.enoughInjectives

/-- The semilinear smooth comparison transfers enough injectives from the
equivariant étale topos. -/
theorem semilinearEtaleGSheaf_enoughInjectives
    (hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X))
    (hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X.obj.V)
    (hG : OpenQuotientsSmall.{max u v, z} (G := G))
    (h : SemilinearEtaleGSheafToposComparisonStatement.{u, v, z, w} X R hX) :
    EnoughInjectives (SemilinearEtaleGSheaf.{u, v, z, w} X.obj.ρAut R) := by
  obtain ⟨hs, hu, hc⟩ := h hμ hG
  let adj := semilinearEtaleSmoothInverseImageAdjunction.{u, v, z, w} X R hX hs
  let _ : IsIso adj.unit := hu
  let _ : IsIso adj.counit := hc
  have := semilinearEquivariantSite_enoughInjectives.{u, v, z, w} X R varyingFieldEtale
    (semilinearEquivariantEtaleTopology X)
  exact EnoughInjectives.of_equivalence adj.toEquivalence.inverse

end Injectives

end Langlands.Analytic.SpaceOverField
