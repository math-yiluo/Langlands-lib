import Langlands.Covering.KazhdanPatterson.KPPrefixTestMatching
import Langlands.Covering.KazhdanPatterson.KPPrincipalTraceFamily

/-! # Square integrability from a comparison with integral multiplicities -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory Filter _root_.Topology HarmonicAnalysis Jacquet BaseChange JacquetLanglands
open Hecke.TestFunction
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

private theorem truncate_contracting {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {N M O : Subgroup G} {t : G} (hg : IsIwahoriContraction K N M O t)
    {ι : Type} (ρ : ι → SmoothRep.{0,0,0} ℂ G) (hρ : ∀ j, (ρ j).IsAdmissible)
    (m : ι → ℕ) (i : ι) (hi : 0 < m i)
    (hs : Summable fun j => (m j : ℂ) * Character.distribution μ (ρ j).representation (hρ j)
      (subgroupIndicator K hK)) :
    ∃ s : Finset ι, i ∈ s ∧ (∀ j ∈ s, 0 < m j) ∧
      ∀ (k : ℕ) (a : ℂ), HasSum (fun j => (m j : ℂ) * Character.distribution μ (ρ j).representation
        (hρ j) (kpContractingTest μ K hK t k)) a →
        ∑ j : s, (m j.val : ℂ) * Character.distribution μ (ρ j.val).representation (hρ j.val)
          (kpContractingTest μ K hK t k) = a := by
  classical
  let d := fun j => Module.finrank ℂ (fixedVectors (ρ j).representation K.toSubgroup)
  let u := (μ.real (K : Set G) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨K.isOpen.measure_ne_zero μ ⟨1,K.one_mem⟩,hK.measure_lt_top.ne⟩)
  have hdim : Summable fun j => ((m j * d j : ℕ) : ℂ) := by
    have h := hs.mul_left u⁻¹
    refine h.congr fun j => ?_
    rw [Character.distribution_subgroupIndicator μ (ρ j).representation (hρ j) K hK, Nat.cast_mul]
    change u⁻¹ * ((m j : ℂ) * (u * (d j : ℂ))) = _
    rw [mul_left_comm (m j : ℂ), inv_mul_cancel_left₀ hu]
  let J := kpFinite_dimension_support hdim
  let s := insert i J.toFinset
  refine ⟨s,Finset.mem_insert_self _ _,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · have hj' : m j * d j ≠ 0 := J.mem_toFinset.mp hj
      exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hj')
  intro k a ha
  let f := fun j => (m j : ℂ) * Character.distribution μ (ρ j).representation (hρ j)
    (kpContractingTest μ K hK t k)
  have hz (j : ι) (hj : j ∉ s) : f j = 0 := by
    have hz' : m j * d j = 0 := by
      by_contra hn
      exact hj (Finset.mem_insert_of_mem (J.mem_toFinset.mpr hn))
    rcases mul_eq_zero.mp hz' with h | h
    · simp [f,h]
    · have := (hρ j).2 K
      have : Subsingleton (fixedVectors (ρ j).representation K.toSubgroup) := Module.finrank_zero_iff.mp h
      dsimp only [f]
      rw [distribution_kpContractingTest μ K hK (ρ j).representation (hρ j) hg,
        Subsingleton.elim (_ ^ k) 0, map_zero, mul_zero]
  exact (Finset.sum_attach s f).trans ((hasSum_sum_of_ne_finset_zero hz).unique ha)

set_option maxHeartbeats 1800000 in
def KPWeightedTraceDiscretenessStatement : Prop :=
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
      (μ : Measure (GeneralLinear (r+1) F)) [μ.IsHaarMeasure] (ν : Measure σ.Extension) [ν.IsHaarMeasure],
    let paired := fun (f : SchwartzBruhat (GeneralLinear (r+1) F)) (ft : SchwartzBruhat σ.Extension) =>
      ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μZ νZ ω f ft
    (∃ U ∈ 𝓝 (1 : σ.Extension), ∀ ft : SchwartzBruhat σ.Extension, (∀ y, ft y ≠ 0 → y ∈ U) →
      ∃ f, paired f ft) ∧
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (η : Measure Q) [η.IsHaarMeasure]
      (π : SmoothRep.{0,0,0} ℂ (GeneralLinear (r+1) F)) (hπ : IsSquareIntegrable π.representation),
      π.representation.IsIrreducible →
    ∀ (ι : Type) (ρ : ι → KPGenuineSmoothRep.{0,0} σ D.topology ε) (hρ : ∀ j, (ρ j).obj.IsAdmissible)
      (m : ι → ℕ) (A : ℂ),
      (∀ f ft, paired f ft → HasSum (fun j => (m j : ℂ) *
        Character.distribution ν (ρ j).obj.representation (hρ j) ft)
        (A * Character.distribution μ π.representation hπ.isAdmissible f)) →
      ∀ i, 0 < m i → Nonempty (UnitaryCentralCharacter (ρ i).obj.representation) →
        (ρ i).obj.IsSquareIntegrableModuloCenter η

set_option maxHeartbeats 3500000 in
theorem kpWeightedTraceDiscreteness : KPWeightedTraceDiscretenessStatement := by
  classical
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
  obtain ⟨νZ,hνZ,U,hU,hm⟩ := kpPrefixTestMatching hn hζ κ H c hH hσ D μZ
  refine ⟨νZ,hνZ,?_⟩
  intro ε μ _ ν _ paired
  constructor
  · refine ⟨U,hU,?_⟩
    intro ft hs
    obtain ⟨f,_,hf⟩ := hm ε ft (.inl hs)
    exact ⟨f,hf⟩
  let : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  have : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  intro Q η _ π hπ hi ι ρ hρ m A hcomp i hmi hu
  let μ₀ := ν.map (projection σ)
  obtain ⟨hμ₀,h⟩ := kpContractingMatchedDensity hn κ H c ε D ν
  obtain ⟨θ,_,hint,V,hV,hdec⟩ := h π hπ hi
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  let s := Measure.haarScalarFactor μ μ₀
  have hs : μ = s • μ₀ := Measure.isMulLeftInvariant_eq_smul _ _
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ (r+1)
  let C := (s : ℂ) * N / d
  apply kpContractingTraceDecay F r n hn σ D ε ι ρ i ν η hρ hu
  intro l B t q
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  intro K hK hsub hdata
  have hg : IsIwahoriContraction K (kpParabolicTriple σ D hn B).U (leviPreimage B σ)
      (kpOppositeParabolicTriple σ D hn B).U t.val := by
    obtain ⟨a,ha,hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn l
    exact hdata.2.2 ⟨t,kpLeviPrefixUniformizerPower_mem_center σ B 1⟩ a ha hmono
  obtain ⟨f,_,hf⟩ := hm ε (subgroupIndicator K hK) (.inl (by
    intro y hy
    apply (show (K : Set σ.Extension) ⊆ U from fun _ h => (hsub h).1)
    by_contra hnot
    exact hy (Set.indicator_of_notMem hnot _)))
  obtain ⟨J,hJ,hpos,htr⟩ := truncate_contracting ν K hK hg (fun j => (ρ j).obj) hρ m i hmi
    (hcomp f _ hf).summable
  refine ⟨J,hJ,fun j => (m j.val : ℝ),fun j => Nat.cast_pos.mpr (hpos j j.property),2,by decide,?_⟩
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  have hlim := ((hdec l K hK (fun _ h => (hsub h).2) hdata).comp ht).const_mul (A * C)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  let ft := kpContractingTest ν K hK t.val (2*k)
  have hft (y : σ.Extension) (hy : ft y ≠ 0) : y ∈ doubleCosetSet K (t.val ^ (2*k)) := by
    rw [← support_doubleCosetIndicator K hK]
    intro hzero
    apply hy
    change (_ : ℂ) • (doubleCosetIndicator K hK (t.val ^ (2*k)) y) = 0
    rw [hzero,smul_zero]
  obtain ⟨g,hg,hpair⟩ := hm ε ft (.inr ⟨l,K,k,hK,fun _ h => (hsub h).1,hdata,hk,hft⟩)
  have hscale : Character.distribution μ π.representation hπ.isAdmissible g =
      C * (∫ x, ft x * θ x ∂ν) := by
    have hv := hint (N⁻¹ • g) ft hg
    rw [map_smul, smul_eq_mul] at hv
    have hd : d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hv]
    unfold C
    rw [← mul_assoc, div_mul_cancel₀ _ hd, mul_assoc, mul_inv_cancel_left₀ hN,
      ← distribution_smul_measure μ₀ π.representation hπ.isAdmissible s g]
    congr 2
  have he := htr (2*k) _ (hcomp g ft hpair)
  rw [hscale] at he
  simp only [Complex.ofReal_natCast]
  rw [he]
  change A * C * (q^(2*k) * ∫ x, ft x * θ x ∂ν) = q^(2*k) * (A * (C * ∫ x, ft x * θ x ∂ν))
  ring

end Langlands.KazhdanPatterson
