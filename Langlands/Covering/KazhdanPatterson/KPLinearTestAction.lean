import Langlands.Covering.KazhdanPatterson.KPLinearTraceWeight
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalTraceClassProof
import Langlands.TraceFormula.AdelicFactorizationLocalControl
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Canonical linear test operators for the spherical expansion -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {V : Finset (FinitePlace K)}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL

open PositiveRealTorus
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K GLG)

local notation "N" => normOneSubgroup K GLG
local notation "ρ" => MonoidHom.comp (canonicalL2BoundedRightAction hGL) (Subgroup.subtype N)

local instance testCuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

private theorem normOneOrbit (x : L₂) : Continuous fun n : N => ρ n x :=
  (continuous_canonicalL2RightAction_orbit hGL x).comp continuous_subtype_val

private theorem normOneMeas (x : L₂) : AEStronglyMeasurable (fun n : N => ρ n x) Measure.haar := by
  let := canonical_finiteIndex K GLG hGL
  let : SecondCountableTopologyEither (N) L₂ := secondCountableTopologyEither_of_left _ _
  exact (normOneOrbit x).stronglyMeasurable.aestronglyMeasurable

private theorem normOneIsometry (n : N) (x : L₂) : ‖ρ n x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hGL n.val x

/-- The ambient integrated action of a test on the quotient by the positive centre. -/
def kpLinearTestAction (f : C_c(N, ℂ)) : L₂ →L[ℂ] L₂ :=
  integratedIsometricAction Measure.haar ρ normOneIsometry normOneMeas f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

set_option maxHeartbeats 1500000 in
theorem kpLinearTestAction_cuspidal (f : C_c(N, ℂ)) :
    (Cusp).orthogonalProjectionOnto ∘L kpLinearTestAction f ∘L (Cusp).subtypeL =
      canonicalNormOneCuspidalIntegratedAction K GLG parabolicDynamic hGL f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) := by
  let := canonical_finiteIndex K GLG hGL
  have hi : ∀ a : N, ∀ x ∈ Cusp, ρ a x ∈ Cusp := fun a x hx =>
    (canonicalFullAEL2CuspidalBoundedRightAction K GLG parabolicDynamic hGL a.val ⟨x, hx⟩).property
  refine IsotypicTrace.compression_integratedIsometricAction ρ (Cusp) hi Measure.haar
    normOneIsometry normOneMeas (fun a x => normOneIsometry a x.val) ?_ f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

theorem kpLinearTestAction_traceClass {I : Type} [Fintype I]
    (e : (canonicalTorus K GLG).toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (f : C_c(N, ℂ)) (hf : letI := canonical_finiteIndex K GLG hGL
      IsPositiveQuotientTestFunction K GLG (canonicalTorus K GLG)
      (canonicalComponent K GLG) (canonical_characterRestrict_injective K GLG
        centralSplitTorusCharacter hGL) I e (isSplitComponent_canonicalComponent K GLG).1.2 f) :
    IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L kpLinearTestAction f ∘L (Cusp).subtypeL) := by
  rw [kpLinearTestAction_cuspidal]
  exact groupSchemeCanonicalCuspidalTraceClass K GLG parabolicDynamic hGL I e f hf

private theorem continuous_place (v : FinitePlace K) : Continuous (kpLinearPlaceMap K r v) :=
  (continuous_ofPlace K _ (.inr v)).comp (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology

/-- Local spherical units insert into the norm-one group by compactness. -/
theorem kpLinearPlaceMap_mem (v : FinitePlace K) (g : FiniteLocalGL K (r + 1) v)
    (hg : g ∈ sphericalSubgroup (padicField v) r) : kpLinearPlaceMap K r v g ∈ N := by
  let C := fun τ : TopologicalSpace (FiniteLocalGL K (r + 1) v) =>
    @Continuous _ _ τ _ (kpLinearPlaceMap K r v)
  have hc := (congrArg C (FiniteAdelicGL.localGL_topology_eq K v (r + 1))).mp
    (continuous_place (r := r) v)
  exact compactSubgroup_le_normOneSubgroup K GLG
    ((sphericalSubgroup (padicField v) r).map (kpLinearPlaceMap K r v))
    ((sphericalOpenSubgroup_isCompact (padicField v) r).image hc) ⟨g, hg, rfl⟩

set_option maxRecDepth 8192 in
theorem kpLinearTestAction_fixed (f : C_c(N, ℂ))
    (hf : ∀ v ∉ V, ∀ g, ∀ hg : g ∈ sphericalSubgroup (padicField v) r, ∀ a : N,
      f (⟨kpLinearPlaceMap K r v g, kpLinearPlaceMap_mem v g hg⟩ * a) = f a)
    (v : FinitePlace K) (hv : v ∉ V) (x : L₂) (g : FiniteLocalGL K (r + 1) v)
    (hg : g ∈ sphericalSubgroup (padicField v) r) :
    canonicalL2LocalAction K r v g (kpLinearTestAction f x) = kpLinearTestAction f x :=
  integratedIsometricAction_leftFixed Measure.haar ρ normOneIsometry normOneMeas f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    ⟨kpLinearPlaceMap K r v g, kpLinearPlaceMap_mem v g hg⟩ (hf v hv g hg) x

variable [CompactSpace (AdeleQuotient K)]

local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem orbitMeas (S : KPLinearIndex K r) (x : cuspidalRealizationClosure K r S.val) :
    AEStronglyMeasurable (fun n : N => kpLinearClosureAction S.val S.property n.val x)
      Measure.haar := by
  let := canonical_finiteIndex K GLG hGL
  let : SecondCountableTopologyEither (N) (cuspidalRealizationClosure K r S.val) :=
    secondCountableTopologyEither_of_left _ _
  have hc : Continuous (fun n : N => kpLinearClosureAction S.val S.property n.val x) :=
    (normOneOrbit x.val).subtype_mk _
  exact hc.stronglyMeasurable.aestronglyMeasurable

/-- The test acting on an individual canonical cuspidal realization. -/
def kpLinearRealizationTest (S : KPLinearIndex K r) (f : C_c(N, ℂ)) :
    cuspidalRealizationClosure K r S.val →L[ℂ] cuspidalRealizationClosure K r S.val :=
  integratedIsometricAction Measure.haar ((kpLinearClosureAction S.val S.property).comp (N).subtype)
    (fun n => kpLinearClosureAction_norm S.val S.property n.val) (orbitMeas S) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

set_option maxHeartbeats 1500000 in
theorem kpLinearCompression_test (S : KPLinearIndex K r) (f : C_c(N, ℂ)) :
    kpLinearCompression K r (kpLinearTestAction f) S = kpLinearRealizationTest S f := by
  have hi := DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure
    K r S.val S.property
  exact IsotypicTrace.compression_integratedIsometricAction ρ (cuspidalRealizationClosure K r S.val)
    (fun n => hi.2.2.1 n.val) Measure.haar normOneIsometry normOneMeas
    (fun n => kpLinearClosureAction_norm S.val S.property n.val) (orbitMeas S) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

end Langlands.KazhdanPatterson
