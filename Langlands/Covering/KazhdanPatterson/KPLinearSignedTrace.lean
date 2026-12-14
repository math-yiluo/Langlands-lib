import Langlands.Covering.KazhdanPatterson.KPLinearSingularDetection
import Langlands.Covering.KazhdanPatterson.KPRankTwoFixedLevelTraceClass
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
set_option maxHeartbeats 2200000
set_option quotPrecheck false
set_option Elab.async false
open RankTwoMoments ArchimedeanUnitary ArchimedeanGL Langlands.HarmonicAnalysis
attribute [local instance] closureComplete ambientSphericalComplete
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
variable (K : Type) [Field K] [NumberField K] (V : Finset (Global.FinitePlace K))
variable (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear 2
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]

section Ordinary
variable [CompactSpace (AdeleQuotient K)]
  (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

open Filter
open scoped _root_.Topology
local notation "A" => integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS)
local notation "N₁" => fun φ : SmoothCompactKernel K 2 => ∫ g, ‖φ.val.val g‖ ∂ν

private theorem correlation_bound (φ : SmoothCompactKernel K 2) :
    ‖A (correlation ν φ)‖ ≤ ((N₁) φ) ^ 2 := by
  have hb : ‖A φ‖ ≤ (N₁) φ := by
    unfold integratedKernel
    exact Langlands.Analysis.integratedIsometricAction_norm_le _ _ _ _ _ _
  rw [integrated_correlation ν (kpLinearArchAction_unitary S hS)
    (integratedKernel_isIntegratedOperator ν _ (kpLinearArchAction_unitary S hS))]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [show ‖(A φ).adjoint‖ = ‖A φ‖ from norm_star _, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- An unbounded ratio to squared L¹ norm provides the small normalized correlations. -/
theorem kpLinear_normalized_correlations (F : SmoothCompactKernel K 2 → ℂ)
    (hu : ∀ R : ℝ, 0 < R → ∃ φ, R * ((N₁) φ) ^ 2 < ‖F φ‖) :
    ∃ (ψ : ℕ → SmoothCompactKernel K 2) (c : ℕ → ℂ), (∀ n, c n * F (ψ n) = 1) ∧
      Tendsto (fun n => c n • A (correlation ν (ψ n))) atTop (𝓝 0) := by
  choose ψ hψ using fun n : ℕ => hu (n + 1) (by positivity)
  have hp (n : ℕ) : 0 < ‖F (ψ n)‖ := lt_of_le_of_lt (by positivity) (hψ n)
  refine ⟨ψ, fun n => (F (ψ n))⁻¹, fun n => inv_mul_cancel₀ (norm_pos_iff.mp (hp n)), ?_⟩
  refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  rw [div_le_div_iff₀ (hp n) (by positivity), one_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (correlation_bound K ν S hS (ψ n)) (by positivity)).trans (hψ n).le

/-- Ordinary discrete word trace on a linear combination of two correlations. -/
def kpSignedOrdinaryTrace (φ χ : SmoothCompactKernel K 2) (a : ℂ) :
    letI : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
    haveI : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
    ∀ m : ∀ w : V, Measure ((G₀) w), [∀ w, (m w).IsHaarMeasure] →
      (∀ w, SchwartzBruhat ((G₀) w)) → List ({v // v ∉ V} × ℕ × ℤ) → ℂ := by
  let : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
  have : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
  intro m hm f l
  exact operatorTrace (ordinaryDiscrete (K := K)
    (ordinaryWordOperator (K := K) V l * kpSignedAmbientTest K 1 V E hE m ν φ χ a f))

/-- Impose a scalar condition on the archimedean part of an ordinary discrete trace. -/
theorem exists_kpSignedOrdinaryTrace (h : KPRankTwoFixedLevelTraceClassStatement)
    (hne : kpLinearSphericalProjection S hS V ≠ 0) (F : SmoothCompactKernel K 2 → ℂ)
    (hu : ∀ R : ℝ, 0 < R → ∃ φ, R * ((N₁) φ) ^ 2 < ‖F φ‖) :
    letI : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
    haveI : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
    ∀ m : ∀ w : V, Measure ((G₀) w), [∀ w, (m w).IsHaarMeasure] →
    ∃ (φ χ : SmoothCompactKernel K 2) (a : ℂ), F φ + a * F χ = 0 ∧
      IsRankTwoOrdinaryTrace S hS V E hE m (kpSignedOrdinaryTrace K V E hE ν φ χ a m) := by
  let : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
  have : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
  intro m hm
  obtain ⟨ψ, c, hc, hψ⟩ := kpLinear_normalized_correlations K ν S hS F hu
  obtain ⟨φ, χ, a, f, ha, hf⟩ := exists_kpAmbientTest_signed K 1 S hS V E hE m ν hne F ψ c hc hψ
  refine ⟨φ, χ, a, ha, kpSignedAmbientTest K 1 V E hE m ν φ χ a,
    kpLinearArchSquare S hS ν V φ + a • kpLinearArchSquare S hS ν V χ, ?_, ⟨f, hf⟩, fun g => ?_⟩
  · intro p b
    have hc' (θ : SmoothCompactKernel K 2) := kpLinearArchSquare_comm S hS ν V θ p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom b)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    exact congrArg₂ (· + ·) (hc' φ).eq (congrArg (a • ·) (hc' χ).eq)
  have he : kpLinearCompression K 1 (kpSignedAmbientTest K 1 V E hE m ν φ χ a g) ⟨S, hS⟩ =
      kpLinearCompression K 1 (kpAmbientTest K 1 V E hE m ν φ g) ⟨S, hS⟩ +
      a • kpLinearCompression K 1 (kpAmbientTest K 1 V E hE m ν χ g) ⟨S, hS⟩ := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [kpSignedAmbientTest, kpLinearCompression, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul]
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro v hv x b hb
    simp only [kpSignedAmbientTest, add_apply, smul_apply, map_add, map_smul,
      kpAmbientTest_outside K 1 V E hE m ν _ g v hv x b hb]
  · have hd (θ : SmoothCompactKernel K 2) := kpAmbientTest_discrete_traceClass K V E hE m ν h θ g
    have hadd := isTraceClass_add _ _ (hd φ) (isTraceClass_smul a _ (hd χ))
    convert hadd using 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [kpSignedAmbientTest, ordinaryDiscrete, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul]
  · rw [he]
    have ht (θ : SmoothCompactKernel K 2) := kpAmbientTest_compression_traceClass K 1 S hS V E hE m ν θ g
    exact isTraceClass_add _ _ (ht φ) (isTraceClass_smul a _ (ht χ))
  · rw [he, kpAmbientTest_compression K 1 S hS V E hE m ν, kpAmbientTest_compression K 1 S hS V E hE m ν,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]

end Ordinary
end Langlands.KazhdanPatterson
