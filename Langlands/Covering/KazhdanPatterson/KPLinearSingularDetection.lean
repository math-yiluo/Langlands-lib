import Langlands.Covering.KazhdanPatterson.KPLinearAmbientTest
import Langlands.Analysis.OperatorTraceStrongContinuity
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2200000
set_option quotPrecheck false
set_option Elab.async false
variable (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

attribute [local instance] closureComplete sphericalComplete
open Langlands.HarmonicAnalysis ArchimedeanGL ArchimedeanUnitary
variable (V : Finset (Global.FinitePlace K))
  (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]
local notation "T₀" => kpLinearClosureTestProduct S hS V E hE m
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]
local notation "Test" => kpAmbientTest K r V E hE m ν
local notation "A" => integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS)
local notation "Q" => kpLinearSphericalProjection S hS V
local notation "C" => fun B => kpLinearCompression K r B ⟨S, hS⟩

open Filter
open scoped _root_.Topology

private theorem trace_tendsto_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →L[ℂ] H) (hB : IsTraceClass B)
    (D : ℕ → H →L[ℂ] H) (hD : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => operatorTrace (B * D n)) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ‖D n‖ ≤ 1 :=
    (hD.norm.eventually (gt_mem_nhds (by simp : ‖(0 : H →L[ℂ] H)‖ < 1))).mono fun _ h => le_of_lt h
  have hs : StronglyTendsTo D atTop 0 := fun x =>
    ((ContinuousLinearMap.apply ℂ H x : (H →L[ℂ] H) →L[ℂ] H).continuous.tendsto _).comp hD
  have ht := operatorTrace_comp_tendsto_of_strong B hB zero_le_one hb hs
  rw [ContinuousLinearMap.zero_comp, operatorTrace_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨-, -, he⟩ := operatorTraceCyclicity H H B (D n) (ContinuousLinearMap.id ℂ H) hB
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at he
  exact he

/-- Small weighted correlations give small compressed traces for each fixed finite test. -/
theorem kpAmbientTest_weighted_trace_tendsto_zero (ψ : ℕ → SmoothCompactKernel K (r+1)) (c : ℕ → ℂ)
    (hψ : Tendsto (fun n => c n • A (correlation ν (ψ n))) atTop (𝓝 0))
    (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    Tendsto (fun n => c n * operatorTrace ((C) (Test (ψ n) f))) atTop (𝓝 0) := by
  have ht := trace_tendsto_zero _ (kpLinearSphericalTest_traceClass S hS V E hE m f)
    (fun n => (c n • A (correlation ν (ψ n))) * Q) (by
      simpa only [zero_mul] using hψ.mul (tendsto_const_nhds (x := Q)))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← operatorTrace_smul _ _ (kpAmbientTest_compression_traceClass K r S hS V E hE m ν _ _),
    kpAmbientTest_compression K r S hS V E hE m ν]
  change operatorTrace (T₀ f * Q * (c n • A (correlation ν (ψ n)) * Q)) =
    operatorTrace (c n • (T₀ f * (Q * A (correlation ν (ψ n)) * Q)))
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, smul_apply, map_smul]

/-- Two smooth correlations with common finite test and arbitrary relative coefficient. -/
def kpSignedAmbientTest (φ χ : SmoothCompactKernel K (r+1)) (a : ℂ)
    (f : ∀ w, SchwartzBruhat ((G₀) w)) := Test φ f + a • Test χ f

/-- Cancel one scalar on correlations without losing the distinguished trace. -/
theorem exists_kpAmbientTest_signed (hne : Q ≠ 0) (F : SmoothCompactKernel K (r+1) → ℂ)
    (ψ : ℕ → SmoothCompactKernel K (r+1)) (c : ℕ → ℂ) (hc : ∀ n, c n * F (ψ n) = 1)
    (hψ : Tendsto (fun n => c n • A (correlation ν (ψ n))) atTop (𝓝 0)) :
    ∃ (φ χ : SmoothCompactKernel K (r+1)) (a : ℂ) (f : ∀ w, SchwartzBruhat ((G₀) w)),
      F φ + a * F χ = 0 ∧ operatorTrace ((C) (kpSignedAmbientTest K r V E hE m ν φ χ a f)) ≠ 0 := by
  obtain ⟨φ, f, hf⟩ := exists_kpAmbientTest_compression_trace_ne_zero K r S hS V E hE m ν hne
  have ht := kpAmbientTest_weighted_trace_tendsto_zero K r S hS V E hE m ν ψ c hψ f
  have hl := (tendsto_const_nhds (x := operatorTrace ((C) (Test φ f)))).add
    ((tendsto_const_nhds (x := -F φ)).mul ht)
  rw [mul_zero, add_zero] at hl
  obtain ⟨n, hn⟩ := (hl.eventually (isOpen_compl_singleton.mem_nhds hf)).exists
  refine ⟨φ, ψ n, -F φ * c n, f, by rw [mul_assoc, hc, mul_one, add_neg_cancel], ?_⟩
  have he (a : ℂ) : (C) (Test φ f + a • Test (ψ n) f) = (C) (Test φ f) + a • (C) (Test (ψ n) f) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [kpLinearCompression, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul]
  have htc := kpAmbientTest_compression_traceClass K r S hS V E hE m ν
  rw [kpSignedAmbientTest, he, operatorTrace_add _ _ (htc φ f) (isTraceClass_smul _ _ (htc (ψ n) f)),
    operatorTrace_smul _ _ (htc (ψ n) f), mul_assoc]
  exact hn

end Langlands.KazhdanPatterson
