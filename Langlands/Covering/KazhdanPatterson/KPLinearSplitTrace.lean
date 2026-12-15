import Langlands.Covering.KazhdanPatterson.KPLinearSplitDetection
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

/-- Two first bumps, a common complementary bump and a scalar for the second correlation. -/
structure KPSplitPair where
  first : KPArchBump K 2
  second : KPArchBump K 2
  common : KPArchBump K 2
  coeff : ℂ

variable (D : KPArchFactors K 2)

/-- The two tests with their shared second factor. -/
def KPSplitPair.tests (p : KPSplitPair K) : SmoothCompactKernel K 2 × SmoothCompactKernel K 2 :=
  ((D.bump p.first p.common).val, (D.bump p.second p.common).val)

section Ordinary
variable [CompactSpace (AdeleQuotient K)]
  (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

open Filter
open scoped _root_.Topology
local notation "A" => integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS)
local notation "N₁" => fun φ : SmoothCompactKernel K 2 => ∫ g, ‖φ.val.val g‖ ∂ν

private theorem normalized_split (F : SmoothCompactKernel K 2 → ℂ) (β : KPArchBump K 2)
    (hu : ∀ R : ℝ, 0 < R → ∃ α, R * (D.bump α β).mass ν ^ 2 < ‖F (D.bump α β).val‖) :
    ∃ (δ₁ : ℕ → KPArchBump K 2) (c : ℕ → ℂ), (∀ n, c n * F (D.bump (δ₁ n) β).val = 1) ∧
      Tendsto (fun n => c n • A (correlation ν (D.bump (δ₁ n) β).val)) atTop (𝓝 0) := by
  let P := fun φ : SmoothCompactKernel K 2 => ∃ α, (D.bump α β).val = φ
  let J := fun φ => if P φ then F φ else 0
  have hu' (R : ℝ) (hR : 0 < R) : ∃ φ, R * ((N₁) φ) ^ 2 < ‖J φ‖ := by
    obtain ⟨α, ha⟩ := hu R hR
    refine ⟨(D.bump α β).val, ?_⟩
    rw [show J (D.bump α β).val = F (D.bump α β).val from ite_eq_left ⟨α, rfl⟩]
    exact ha
  obtain ⟨ψ, c, hc, hψ⟩ := kpLinear_normalized_correlations K ν S hS J hu'
  have hp (n : ℕ) : P (ψ n) := by
    by_contra hn
    have h := hc n
    simp [J, hn] at h
  choose δ₁ hδ₁ using (show ∀ n, ∃ α, (D.bump α β).val = ψ n from hp)
  refine ⟨δ₁, c, fun n => ?_, ?_⟩
  · rw [hδ₁]
    simpa only [J, ite_eq_left (hp n)] using hc n
  · simp only [hδ₁]
    exact hψ

local notation "C" => fun B => kpLinearCompression K 1 B ⟨S, hS⟩

/-- The scalar relation can be imposed by changing only the first bump and taking
an appropriate linear combination of the projected correlations. -/
theorem exists_kpSplitSignedOrdinaryTrace (h : KPRankTwoFixedLevelTraceClassStatement)
    (hne : kpLinearSphericalProjection S hS V ≠ 0) (F : SmoothCompactKernel K 2 → ℂ)
    (hu : ∀ β, ∀ R : ℝ, 0 < R → ∃ α, R * (D.bump α β).mass ν ^ 2 < ‖F (D.bump α β).val‖) :
    letI : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
    haveI : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
    ∀ m : ∀ w : V, Measure ((G₀) w), [∀ w, (m w).IsHaarMeasure] →
    ∃ p : KPSplitPair K, let t := p.tests K D
      F t.1 + p.coeff * F t.2 = 0 ∧
      IsRankTwoOrdinaryTrace S hS V E hE m (kpSignedOrdinaryTrace K V E hE ν t.1 t.2 p.coeff m) := by
  let : ∀ w : V, MeasurableSpace ((G₀) w) := fun _ => borel _
  have : ∀ w : V, BorelSpace ((G₀) w) := fun _ => ⟨rfl⟩
  intro m hm
  obtain ⟨α, β, f, hf₀⟩ := exists_kpLinearSplit_trace_ne_zero S hS ν V E hE m D hne
  let φ := (D.bump α β).val
  let T := kpAmbientTest K 1 V E hE m ν
  have hf : operatorTrace ((C) (T φ f)) ≠ 0 := by
    dsimp only [T]
    rw [kpAmbientTest_compression K 1 S hS V E hE m ν]
    exact hf₀
  obtain ⟨δ₁, c, hc, hψ⟩ := normalized_split K ν D S hS F β (hu β)
  let ψ := fun n => (D.bump (δ₁ n) β).val
  have ht := kpAmbientTest_weighted_trace_tendsto_zero K 1 S hS V E hE m ν ψ c hψ f
  have hl := (tendsto_const_nhds (x := operatorTrace ((C) (T φ f)))).add
    ((tendsto_const_nhds (x := -F φ)).mul ht)
  rw [mul_zero, add_zero] at hl
  obtain ⟨n, hn⟩ := (hl.eventually (isOpen_compl_singleton.mem_nhds hf)).exists
  let χ := ψ n
  let a := -F φ * c n
  refine ⟨⟨α, δ₁ n, β, a⟩, ?_⟩
  change F φ + a * F χ = 0 ∧ IsRankTwoOrdinaryTrace S hS V E hE m (kpSignedOrdinaryTrace K V E hE ν φ χ a m)
  have he (g : ∀ w, SchwartzBruhat ((G₀) w)) : (C) (kpSignedAmbientTest K 1 V E hE m ν φ χ a g) =
      (C) (T φ g) + a • (C) (T χ g) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [T, kpSignedAmbientTest, kpLinearCompression, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul]
  dsimp only [T] at he
  refine ⟨by unfold a χ ψ; rw [mul_assoc, hc, mul_one, add_neg_cancel],
    kpSignedAmbientTest K 1 V E hE m ν φ χ a,
    kpLinearArchSquare S hS ν V φ + a • kpLinearArchSquare S hS ν V χ, ?_, ?_, ?_⟩
  · intro p b
    have hc' (θ : SmoothCompactKernel K 2) := kpLinearArchSquare_comm S hS ν V θ p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom b)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    exact congrArg₂ (· + ·) (hc' φ).eq (congrArg (a • ·) (hc' χ).eq)
  · refine ⟨f, ?_⟩
    have htc := kpAmbientTest_compression_traceClass K 1 S hS V E hE m ν
    rw [he, operatorTrace_add _ _ (htc φ f) (isTraceClass_smul _ _ (htc χ f)),
      operatorTrace_smul _ _ (htc χ f)]
    unfold a
    rw [mul_assoc]
    exact hn
  intro g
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
  · rw [he]
    rw [kpAmbientTest_compression K 1 S hS V E hE m ν, kpAmbientTest_compression K 1 S hS V E hE m ν,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]

end Ordinary
end Langlands.KazhdanPatterson
