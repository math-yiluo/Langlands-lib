import Langlands.Covering.KazhdanPatterson.KPOrdinaryRestrictedTraceStatement
import Langlands.Analysis.CompressionSubspace
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
open HarmonicAnalysis
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace LocalFieldTopology.generalLinear_secondCountableTopology

open GeneralLinearLocalChart ArchimedeanUnitary ArchimedeanGL

private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K (1 + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (1 + 1)
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K (1 + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (1 + 1)

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

section Factor
variable {K : Type} [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "U" => integralOpenSubgroup K 1
local notation "hU" => isCompact_integralOpenSubgroup K 1
local notation "m₀" => localHaar K 1
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph K (1 + 1)
local notation "μ∞" => archimedeanChartHaar e∞
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 p

variable {P : Submodule ℂ (CanonicalL2 K 1)} [CompleteSpace P]

private theorem scale_eq (D : SummandFactorization hGL U hU m₀ μ∞ P) {c : ℝ} (hc : KPOrdinaryHaarScale K c) : D.c = c := by
  obtain ⟨W⟩ := (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts
    (InfiniteAdelicGroupPoints K GLG)))
  have h0 : μ∞ (W : Set (InfiniteAdelicGroupPoints K GLG)) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior μ∞ W.interior_nonempty).ne'
  have ht : μ∞ (W : Set (InfiniteAdelicGroupPoints K GLG)) ≠ ⊤ := W.isCompact.measure_lt_top.ne
  have h := (D.box W W.isCompact.isClosed.measurableSet h0 ht).symm.trans (hc.2 W)
  rw [Finset.prod_eq_one (fun p _ => localHaar_integralOpenSubgroup K 1 p), mul_one, mul_comm _ (ENNReal.ofReal c)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff D.c_pos.le hc.1.le).mp ((ENNReal.mul_left_inj h0 ht).mp h)

private def summandData (D : SummandFactorization hGL U hU m₀ μ∞ P) : RestrictedTraceSummand hGL U hU m₀ μ∞ P :=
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

private theorem restricted_formula (B : RestrictedTraceSummand hGL U hU m₀ μ∞ P)
    (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K (1 + 1))
    (f : ∀ p : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K GLG (.inr p)))
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L kpLinearRestrictedAction V g f ∘L P.subtypeL)) :
    operatorTrace (P.orthogonalProjectionOnto ∘L kpLinearRestrictedAction V g f ∘L P.subtypeL) =
      if B.HasFixedLinesOutside V then (B.scale : ℂ) *
        operatorTrace (integratedKernel (leftHaarMeasure K (1 + 1)) (B.chartedInfiniteRepresentation e∞)
          (B.chartedInfiniteRepresentation_irreducible e∞).1 g) *
          ∏ p ∈ V, Character.distribution (m₀ p) (B.ρ p) (B.admissible p) (f p) else 0 := by
  let L := B.infiniteOperator _ (integrable_archimedeanKernel_pullback e∞ g)
  have h := trace_restrictedAdelicTest_corner hGL U hU m₀ B.ρ B.admissible P V ∅ B.bad (by simp)
    (fun p _ => localHaar_integralOpenSubgroup K 1 p)
    (fun p _ => (SphericalTraceChart.ofGeneralLinear K 1 p).finrank_fixedVectors_le_one (hU p)
      (B.ρ p) (B.admissible p) (B.irreducible p)) B.fixed_line
    (fun x => g.val.val (e∞ x)) ((B.scale : ℂ) * operatorTrace L)
    (fun R hR => B.trace_factor R hR _ (integrable_archimedeanKernel_pullback e∞ g)
      (B.infiniteOperator_isTraceClass_of_chart e∞ archimedeanUnitaryTraceClass g)) f (fun _ => 1) (fun _ => 1)
    (fun _ hp => (Finset.notMem_empty _ hp).elim) (fun _ hp => (Finset.notMem_empty _ hp).elim)
  rw [Finset.union_empty, Finset.prod_empty, mul_one] at h
  have heq : L = integratedKernel (leftHaarMeasure K (1 + 1)) (B.chartedInfiniteRepresentation e∞)
      (B.chartedInfiniteRepresentation_irreducible e∞).1 g :=
    ContinuousLinearMap.ext fun x => B.isIntegratedOperator_charted e∞ g x
  rw [← heq]
  exact h (kpLinearRestrictedTest_integrable V g f) ht

private local instance (p : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion) := borel _
private local instance (p : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion) := ⟨rfl⟩

private theorem character_completion (B : RestrictedTraceSummand hGL U hU m₀ μ∞ P)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm) (p : Global.FinitePlace K)
    (W : Type) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion) W)
    (hτ : IsAdmissible τ) (hi : τ.IsIrreducible)
    (ho : ∃ J : W →ₗ[ℂ] CanonicalL2 K 1, J ≠ 0 ∧ LinearMap.range J ≤ P ∧
      IsOccurrence (canonicalL2BoundedRightAction hGL) (kpLinearTestPlace p (e p) 1) τ J)
    (f : SchwartzBruhat (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion)) :
    let C := kpLinearCompletionChart p (e p) (he p).1 (he p).2 1
    letI := C.isHaarMeasure_map (m₀ p)
    Character.distribution (m₀ p) (B.ρ p) (B.admissible p) (Hecke.TestFunction.pullback C.toHomeomorph f) =
      Character.distribution ((m₀ p).map C) τ hτ f := by
  intro C
  let := C.isHaarMeasure_map (m₀ p)
  obtain ⟨J,hne,hJP,hJ⟩ := ho
  have hs := isAdmissible_comp_continuousMulEquiv τ C hτ
  have hi' := (isIrreducible_comp_continuousMulEquiv_iff τ C).mpr hi
  obtain ⟨E,hE⟩ := B.localIsotypy p W (τ.comp C.toMonoidHom) hs.1 hi' J hne hJP (by
    intro y x
    have hj : kpLinearTestPlace p (e p) 1 (C y) = ofPlace K GLG (.inr p) y :=
      congrArg (ofPlace K GLG (.inr p)) (C.symm_apply_apply y)
    have h := hJ (C y) x
    rw [hj] at h
    exact h)
  have h := Character.distribution_eq_of_equivariant (m₀ p) (τ.comp C.toMonoidHom) hs
    (B.ρ p) (B.admissible p) E hE
  rw [← h, BaseChange.distribution_comp_equiv C _ τ hτ hs]
  congr 1
  ext x
  exact congrArg f (C.apply_symm_apply x)

private theorem restricted_tc (hr : KPRankTwoLocalResidualStatement) [CompactSpace (AdeleQuotient K)]
    (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K (1 + 1))
    (f : ∀ p : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K GLG (.inr p))) :
    IsTraceClass (ordinaryDiscrete (K := K) (kpLinearRestrictedAction V g f)) := by
  rw [tcDisc]
  have ht := kpLinearRestrictedTest_regular V g f
  have hf := kpLinearRestrictedTest_integrable V g f
  have h := kpCanonical_traceClass_of_commuting hGL (kpResidualSpace K GLG parabolicDynamic hGL)
    (kpResidualSpace_invariant K GLG parabolicDynamic hGL) (kpRankTwoResidualCommutativity_of_local hr K)
    _ hf ht
  exact kpDiscrete_traceClass_of_residual K GLG parabolicDynamic hGL _ hf ht h

end Factor

/-- Exact restricted trace factorization applies to all contributing ordinary
summands with the same normalization of the global Haar measure. -/
theorem kpOrdinaryRestrictedTrace : KPOrdinaryRestrictedTraceStatement := by
  intro hr K _ _ _ c hc H R Fv V e he G j
  let : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  have : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  intro m
  have : ∀ p, (m p).IsHaarMeasure := fun p =>
    (kpLinearCompletionChart p.val (e p.val) (he p.val).1 (he p.val).2 1).isHaarMeasure_map
      (GeneralLinearLocalChart.localHaar K 1 p.val)
  intro T
  have ht : ∀ g f, IsTraceClass (ordinaryDiscrete (K := K) (T g f)) :=
    fun g f => restricted_tc hr V g (kpLinearCompletionTests e he V f)
  refine ⟨ht, ?_⟩
  rintro A P hPA hi ⟨g₀,f₀,hne⟩
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let hGL := isConnectedReductive_generalLinear K (Fin (1 + 1))
  let eArch := GeneralLinearGroupPoints.infiniteHomeomorph K (1 + 1)
  have : CompleteSpace P := hi.1.completeSpace_coe
  have : ∀ p : Global.FinitePlace K, TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr p)) :=
    fun p => GeneralLinearLocalChart.totallyDisconnectedSpace K 1 p
  obtain ⟨D⟩ := nonempty_summandFactorization hGL (integralOpenSubgroup K 1)
    (isCompact_integralOpenSubgroup K 1) (localHaar K 1) (archimedeanChartHaar eArch)
    groupSchemeL2ExactRestrictedTraceFactorization (isUniformlyIntegral_glIntegralFamily K (1 + 1))
    (eventually_mem_integralOpenSubgroup K 1) (Filter.Eventually.of_forall (localHaar_integralOpenSubgroup K 1))
    P hi
  let B := summandData D
  let σ := B.chartedInfiniteRepresentation eArch
  have hσ := B.chartedInfiniteRepresentation_irreducible eArch
  refine ⟨B.H, inferInstance, inferInstance, inferInstance, σ, hσ, B.chartedInfiniteOccurrence eArch, ?_⟩
  have heq (g f) : kpDiscreteTraceWeight A (T g f) P =
      if B.HasFixedLinesOutside V then (c : ℂ) *
        operatorTrace (integratedKernel (leftHaarMeasure K (1 + 1)) σ hσ.1 g) *
          ∏ p ∈ V, Character.distribution (localHaar K 1 p) (B.ρ p) (B.admissible p)
            (kpLinearCompletionTests e he V f p) else 0 := by
    let D₀ := discreteSpectrum K GLG hGL
    have : CompleteSpace (P.comap D₀.subtype) := (hi.1.preimage D₀.subtypeL.continuous).completeSpace_coe
    have hPD : P ≤ D₀ := (le_sSup (s := {X | IsIrreducibleSubrepresentation (canonicalAction K 1) X}) hi).trans
      (Submodule.le_topologicalClosure _)
    have htc := (compression_traceClass_of_comap D₀ P hPD _ (isTraceClass_compression _ _
      ((tcDisc (K := K) _).mp (ht g f)))).1
    have hw : kpDiscreteTraceWeight A (T g f) P =
        operatorTrace (P.orthogonalProjectionOnto ∘L T g f ∘L P.subtypeL) :=
      dite_eq_left (And.intro hPA hi.1)
    have hscale : B.scale = c := scale_eq D hc
    rw [hw, ← hscale]
    exact restricted_formula B V g (kpLinearCompletionTests e he V f) htc
  have hline : B.HasFixedLinesOutside V := by
    by_contra h
    exact hne ((heq g₀ f₀).trans (ite_eq_right h))
  intro W _ _ τ hτ hiτ ho g f
  rw [heq, ite_eq_left hline, ← Finset.prod_attach V]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  rw [kpLinearCompletionTests, dite_eq_left p.property]
  exact character_completion B e he p.val (W p) (τ p) (hτ p) (hiτ p) (ho p) (f p)

end Langlands.KazhdanPatterson
