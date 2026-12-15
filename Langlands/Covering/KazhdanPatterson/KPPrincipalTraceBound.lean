import Langlands.Covering.KazhdanPatterson.KPSmallCentralMatching
import Langlands.Covering.KazhdanPatterson.KPMatchedTraceDensity
import Langlands.Covering.KazhdanPatterson.KPCoverPrincipalBound
import Langlands.Representation.Character.CornerTrace

/-! # Linear trace bounds for central matches of principal indicators -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory ValuativeRel BaseChange JacquetLanglands Conductor Filter Set PrincipalLayer
open HarmonicAnalysis
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal _root_.Topology
attribute [local instance] trivialCoefficientAction

private theorem indicator_estimate {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (J : OpenSubgroup E)
    (hJ : IsCompact (J : Set E)) (θ : E → ℂ) :
    ‖∫ g, Hecke.TestFunction.subgroupIndicator J hJ g * θ g ∂ν‖ ≤ ∫ g in J, ‖θ g‖ ∂ν := by
  have he : (∫ g in J, θ g ∂ν) = ∫ g, Hecke.TestFunction.subgroupIndicator J hJ g * θ g ∂ν := by
    rw [← integral_indicator J.isOpen.measurableSet]
    apply integral_congr_ae (Eventually.of_forall fun g => ?_)
    by_cases hg : g ∈ J <;> simp [Hecke.TestFunction.subgroupIndicator_apply, hg]
  rw [← he]
  exact norm_integral_le_integral_norm _

def KPPrincipalTraceBoundStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)],
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μZ : Measure Fˣ) [μZ.IsHaarMeasure],
    ∃ νZ : Measure (Subgroup.center σ.Extension), νZ.IsHaarMeasure ∧
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (μ : Measure (GeneralLinear (r+1) F)) [μ.IsHaarMeasure] (ν : Measure σ.Extension) [ν.IsHaarMeasure]
      {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear (r+1) F) V)
      (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : OpenSubgroup σ.Extension, IsCompact (S : Set σ.Extension) →
      InjOn (projection σ) (S : Set σ.Extension) → ∀ᶠ m : ℕ in atTop,
      let J := upstairs (projection σ) S (m * 2)
      ∃ (f : SchwartzBruhat (GeneralLinear (r+1) F)) (ft : SchwartzBruhat σ.Extension),
        (∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft) ∧
        (∀ g, ft g = (J : Set σ.Extension).indicator (fun _ => (1 : ℂ)) g) ∧
        0 < ν.real J ∧
        (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ σ.Extension W)
          (hρ : IsAdmissible ρ), Character.distribution ν ρ hρ ft =
            (ν.real J : ℂ) * (Module.finrank ℂ (fixedVectors ρ J) : ℂ)) ∧
        ‖Character.distribution μ π hπ.isAdmissible f‖ ≤
          ν.real J * (C * (Nat.card 𝓀[F] : ℝ) ^ (m*((r+1)*r)))

set_option maxHeartbeats 2500000 in
theorem kpPrincipalTraceBound : KPPrincipalTraceBoundStatement := by
  intro F _ _ _ _ _ r n _ _ hn hζ κ H c hH σ hσ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  intro _ _ _ _ μZ _
  obtain ⟨νZ,hνZ,U,hU,hm⟩ := kpSmallCentralMatching (Nat.succ_pos r) hn hζ κ H c hH hσ D μZ
  refine ⟨νZ,hνZ,?_⟩
  intro ε μ _ ν _ V _ _ π hπ hi
  let p := projection σ
  let η := ν.map p
  obtain ⟨hη,h⟩ := kpMatchedTraceDensity hn κ H c ε D ν
  obtain ⟨B,θ,hB,hl,hθ,he⟩ := h π hπ hi
  obtain ⟨C,hC,hb⟩ := kpCoverPrincipalBound F r n σ D hn ν B hB
  let s := Measure.haarScalarFactor μ η
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have hs : μ = s • η := Measure.isMulLeftInvariant_eq_smul _ _
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ (r+1)
  let A := (s : ℂ) * N / d
  refine ⟨‖A‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro S hS hinj
  let P := determinantPowerOpenSubgroup n hn (r+1)
  have hsmall : p ⁻¹' (U ∩ (P : Set _)) ∈ 𝓝 (1 : σ.Extension) := by
    apply D.continuous_projection.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact inter_mem hU (P.isOpen.mem_nhds P.one_mem)
  have ht : Tendsto (fun m : ℕ => m*2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m*2 by omega) tendsto_id
  filter_upwards [ht.eventually (PrincipalLayer.eventually_mem p S hinj D.isOpenMap_projection hsmall),
    hb S hinj] with m hm' hbound J
  let K : OpenSubgroup σ.Extension := ⟨J,upstairs_open p S D.continuous_projection _⟩
  have hk : IsCompact (K : Set σ.Extension) := hS.of_isClosed_subset K.isClosed fun _ hg => hg.1
  let ft := Hecke.TestFunction.subgroupIndicator K hk
  have hsupp (g : σ.Extension) (hg : ft g ≠ 0) : p g ∈ U ∩ (P : Set _) := by
    have hg' : g ∈ J := by
      by_contra hnot
      exact hg (Set.indicator_of_notMem hnot _)
    exact hm' g hg'.1 hg'.2
  obtain ⟨f,hf,hpair⟩ := hm ε ft (fun g hg => (hsupp g hg).1) (fun g hg => (hsupp g hg).2)
  refine ⟨f,ft,hpair,fun _ => rfl, ?_, ?_, ?_⟩
  · exact ENNReal.toReal_pos (K.isOpen.measure_ne_zero ν ⟨1,K.one_mem⟩) hk.measure_lt_top.ne
  · intro W _ _ ρ hρ
    exact Character.distribution_subgroupIndicator ν ρ hρ K hk
  have hv : (∫ g, ft g * θ g ∂ν) = d * (N⁻¹ * Character.distribution η π hπ.isAdmissible f) := by
    have hv := he (N⁻¹ • f) ft hf
    rw [map_smul, smul_eq_mul] at hv
    exact hv
  have hscale : Character.distribution μ π hπ.isAdmissible f = A * (∫ g, ft g * θ g ∂ν) := by
    have hd : d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hv]
    unfold A
    rw [← mul_assoc, div_mul_cancel₀ _ hd]
    rw [mul_assoc, mul_inv_cancel_left₀ hN, ← distribution_smul_measure η π hπ.isAdmissible s f]
    congr 2
  rw [hscale, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ((indicator_estimate ν K hk θ).trans
    (hbound θ (hl.integrableOn_isCompact hk) (fun g _ hg => hθ g hg))) (norm_nonneg A)) ?_
  exact le_of_eq (by ring)

#check KPPrincipalTraceBoundStatement
end Langlands.KazhdanPatterson
