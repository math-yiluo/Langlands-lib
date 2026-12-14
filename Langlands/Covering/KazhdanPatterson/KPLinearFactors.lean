import Langlands.Automorphic.CuspidalWhittakerBandBound
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof
import Langlands.TraceFormula.DivisionAlgebraRestrictedSummands
import Langlands.TraceFormula.GeneralLinearSphericalIsolation
import Langlands.TraceFormula.SummandFactorization
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.Covering.KazhdanPatterson.KPLinearTraceWeight
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationProof

/-! # Simultaneous linear factors with common Haar normalization -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanUnitary ArchimedeanGL
local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "U" => integralOpenSubgroup K r
local notation "hU" => isCompact_integralOpenSubgroup K r
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph K (r + 1)
local notation "μ∞" => archimedeanChartHaar e∞

local instance (p : FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

local instance kpLinearFactorsCuspidalComplete (S : KPLinearIndex K r) :
    CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)


private def exactFactors (S : KPLinearIndex K r) :
    SummandFactorization hGL U hU (localHaar K r) μ∞ (cuspidalRealizationClosure K r S.val) :=
  Classical.choice (nonempty_summandFactorization hGL U hU (localHaar K r) μ∞
    groupSchemeL2ExactRestrictedTraceFactorization (isUniformlyIntegral_glIntegralFamily K (r + 1))
    (eventually_mem_integralOpenSubgroup K r) (Filter.Eventually.of_forall (localHaar_integralOpenSubgroup K r))
    _ (DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure K r S.val S.property))

/-- The factor data used for every test of a cuspidal realization. -/
def kpLinearFactors (S : KPLinearIndex K r) :
    RestrictedTraceSummand hGL U hU (localHaar K r) μ∞ (cuspidalRealizationClosure K r S.val) :=
  let D := exactFactors S
  { V := D.V
    ρ := D.ρ
    admissible := D.admissible
    irreducible := D.irreducible
    localOccurrence := D.embedding
    localIsotypy := D.unique
    H := D.H
    σ := D.σ
    norm_apply := D.norm_σ
    measurable_orbit := D.measurable_σ
    continuous := D.continuous_σ
    infiniteIrreducible := D.irreducible_σ
    infiniteOccurrence := D.embedding_σ
    infiniteIsotypy := D.unique_σ
    bad := D.Ebad
    fixed_line := fun p hp => (D.spherical p hp).2
    character := D.heckeCharacter
    character_on_summand := D.cornerAction_smooth
    character_bound := D.norm_heckeCharacter_le
    character_star := D.heckeCharacter_star
    character_on_factor := D.cornerAction_local
    scale := D.c
    scale_pos := D.c_pos
    trace_factor := D.trace_formula }

/-- One positive normalization works simultaneously on every realization. -/
theorem kpLinearFactors_commonScale (K : Type) [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : KPLinearIndex K r, (kpLinearFactors S).scale = c := by
  cases isEmpty_or_nonempty (KPLinearIndex K r) with
  | inl h => exact ⟨1, one_pos, fun S => isEmptyElim S⟩
  | inr h =>
    obtain ⟨S⟩ := h
    exact ⟨(exactFactors S).c, (exactFactors S).c_pos, fun T => (exactFactors T).c_eq (exactFactors S)⟩

variable (S : KPLinearIndex K r)

/-- The infinite factor in matrix coordinates. -/
def kpLinearInfiniteRepresentation : InfiniteAdelicGL K (r + 1) →*
    ((kpLinearFactors S).H →L[ℂ] (kpLinearFactors S).H) :=
  (kpLinearFactors S).chartedInfiniteRepresentation e∞

/-- The same archimedean operator that occurs in the restricted trace formula. -/
def kpLinearInfiniteOperator (g : SmoothCompactKernel K (r + 1)) :
    (kpLinearFactors S).H →L[ℂ] (kpLinearFactors S).H :=
  (kpLinearFactors S).infiniteOperator (fun x => g.val.val (e∞ x))
    (integrable_archimedeanKernel_pullback e∞ g)

theorem kpLinearInfiniteRepresentation_irreducible :
    IsIrreducibleUnitaryRepresentation (kpLinearInfiniteRepresentation S) :=
  (kpLinearFactors S).chartedInfiniteRepresentation_irreducible e∞

theorem kpLinearInfiniteOperator_integrated (g : SmoothCompactKernel K (r + 1)) :
    IsIntegratedOperator (leftHaarMeasure K (r + 1)) (kpLinearInfiniteRepresentation S) g
      (kpLinearInfiniteOperator S g) :=
  (kpLinearFactors S).isIntegratedOperator_charted e∞ g

theorem kpLinearInfiniteOperator_traceClass (g : SmoothCompactKernel K (r + 1)) :
    IsTraceClass (kpLinearInfiniteOperator S g) :=
  (kpLinearFactors S).infiniteOperator_isTraceClass_of_chart e∞ archimedeanUnitaryTraceClass g

theorem kpLinearFactors_fixedDim_le (v : FinitePlace K) :
    (kpLinearFactors S).fixedDim v ≤ 1 :=
  (SphericalTraceChart.ofGeneralLinear K r v).finrank_fixedVectors_le_one (hU v)
    ((kpLinearFactors S).ρ v) ((kpLinearFactors S).admissible v) ((kpLinearFactors S).irreducible v)

open Langlands.HarmonicAnalysis
open Classical

/-- The finite product uses exactly the displayed set of places. A missing fixed line
outside that set forces the trace to vanish. -/
theorem kpLinearFactors_trace (V : Finset (FinitePlace K)) (g : SmoothCompactKernel K (r + 1))
    (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K GLG (.inr v)))
    (hf : Integrable (restrictedAdelicTest U V (fun x => g.val.val (e∞ x)) f)
      (Measure.haar : Measure (AdelicGroupPoints K GLG)))
    (ht : IsTraceClass ((cuspidalRealizationClosure K r S.val).orthogonalProjectionOnto ∘L
      canonicalIntegratedAction K GLG hGL _ hf ∘L (cuspidalRealizationClosure K r S.val).subtypeL)) :
    operatorTrace ((cuspidalRealizationClosure K r S.val).orthogonalProjectionOnto ∘L
      canonicalIntegratedAction K GLG hGL _ hf ∘L (cuspidalRealizationClosure K r S.val).subtypeL) =
      if (kpLinearFactors S).HasFixedLinesOutside V then
        ((kpLinearFactors S).scale : ℂ) * operatorTrace (kpLinearInfiniteOperator S g) *
          ∏ v ∈ V, Character.distribution (localHaar K r v) ((kpLinearFactors S).ρ v)
            ((kpLinearFactors S).admissible v) (f v)
      else 0 := by
  let A := kpLinearFactors S
  have h := trace_restrictedAdelicTest_corner hGL U hU (localHaar K r) A.ρ A.admissible
    (cuspidalRealizationClosure K r S.val) V ∅ A.bad (by simp)
    (fun p _ => localHaar_integralOpenSubgroup K r p)
    (fun p _ => kpLinearFactors_fixedDim_le S p) A.fixed_line
    (fun x => g.val.val (e∞ x)) ((A.scale : ℂ) * operatorTrace (kpLinearInfiniteOperator S g))
    (fun R hR => A.trace_factor R hR _ (integrable_archimedeanKernel_pullback e∞ g)
      (kpLinearInfiniteOperator_traceClass S g)) f (fun _ => 1) (fun _ => 1)
    (fun _ hp => (Finset.notMem_empty _ hp).elim) (fun _ hp => (Finset.notMem_empty _ hp).elim)
  rw [Finset.union_empty, Finset.prod_empty, mul_one] at h
  exact h hf ht

open OperatorDeterminantSlice

attribute [local instance] associatedSpectrumRationalGroup
  associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup
  associatedSpectrumFormsGroup
  associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup
  associatedSpectrumLocalGroup

/-- Compare the fixed spaces using the actual local representation in the spectral presentation. -/
theorem kpLinearFactors_presented (P : CuspidalSpectralPresentation.{0, 0} S.val)
    (v : FinitePlace K) (hi : (P.localComponent v).IsIrreducible) :
    Nonempty ((localRealizationPlaceRepresentation (P.localComponent v)).Equiv
      ((kpLinearFactors S).ρ v)) := by
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S.val S.property
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.val.realization (Nat.succ_ne_zero r)
    S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hb : ComputesBandInnerProduct S.val.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.val.realization (Nat.succ_ne_zero r)
      S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hj := exists_canonicalRealizationCompletion K r S.val χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  exact canonicalPresentedLocalEquivOfIsotypy K r v hj P hi _ ((kpLinearFactors S).localIsotypy v)

/-- A spectral presentation supplies every required outside fixed line. -/
theorem kpLinearFactors_fixedLines (P : CuspidalSpectralPresentation.{0, 0} S.val)
    {V : Finset (FinitePlace K)} (hV : P.exceptional ⊆ V) :
    (kpLinearFactors S).HasFixedLinesOutside V := by
  intro v hv
  have h := fun h' => hv (hV h')
  have hi := (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr
    (P.unramified.irreducible v h)
  obtain ⟨e⟩ := kpLinearFactors_presented S P v hi
  obtain ⟨x, hx, hfix⟩ := P.presentation.localComponent_exists_integral_fixed P.finiteSlice.nonzero
    v (fun hv' => h (P.unramified.exceptional_subset hv'))
  let A := kpLinearFactors S
  let L := (U v).toSubgroup
  let y : fixedVectors (localRealizationPlaceRepresentation (P.localComponent v)) L :=
    ⟨x, fun g => hfix _ g.property⟩
  have hy : y ≠ 0 := fun h0 => hx (congrArg Subtype.val h0)
  have : Nontrivial (fixedVectors (A.ρ v) L) :=
    ⟨_, _, (fixedVectorsEquiv e L).map_ne_zero_iff.mpr hy⟩
  have := (A.admissible v).2 (U v)
  exact le_antisymm (kpLinearFactors_fixedDim_le S v)
    (Module.finrank_pos (R := ℂ) (M := fixedVectors (A.ρ v) L))

/-- The product branch of the product formula applies at every index carrying
an attached system whose exceptional set is contained in the displayed set. -/
theorem kpLinearFactors_fixedLines_of_system
    {s : Langlands.Unramified.SpectralSystem (FinitePlace K) (r + 1)}
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.val.isoClass s)
    {V : Finset (FinitePlace K)} (hV : s.exceptional ⊆ V) :
    (kpLinearFactors S).HasFixedLinesOutside V := by
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S.val s).mp hs
  exact kpLinearFactors_fixedLines S P hV

end Langlands.KazhdanPatterson
