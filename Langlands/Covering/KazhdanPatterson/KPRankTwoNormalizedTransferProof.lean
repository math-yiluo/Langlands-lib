import Langlands.Covering.KazhdanPatterson.KPRankTwoNormalizedTransferStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalMatchingProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_inl inl projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 3600000 in
/-- Simultaneous normalized orbital and trace transfer, independent of parity. -/
theorem kpRankTwoNormalizedTransfer : KPRankTwoNormalizedTransferStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := LocalFieldTopology.generalLinear_secondCountableTopology F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : Finite (projection G).ker := finite_ker_projection G hn
  have : SecondCountableTopology G.Extension := D.secondCountableTopology (projection_surjective G)
  have : PolishSpace G.Extension := QuotientIntegration.polishSpace_of_locallyCompact_group _
  let : MeasurableSpace (GeneralLinear 2 F) := borel _
  have : BorelSpace (GeneralLinear 2 F) := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro ft ha
  let _ : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  have hcard : Fintype.card (rootsOfUnity n F) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity
  have havg : (fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F,
      (ε.val z : ℂ) * ft (inl G z * y)) = (ft : G.Extension → ℂ) := by
    funext y
    have ht (a) : (ε.val a : ℂ) * ft (inl G a * y) = ft y := by
      rw [ha, mul_inv_cancel_left₀ (ε.val a).ne_zero]
    simp only [finsum_eq_sum_of_fintype, ht, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne n) _
  have match_iff (f : SchwartzBruhat (GeneralLinear 2 F)) :
      KPRankTwoMatching hn K H ε f ft ↔ KPStarOrbitalMatch hn K H 0 f ft := by
    unfold KPRankTwoMatching
    dsimp only
    rw [havg]
    rfl
  constructor
  · rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨f, hmatch⟩ := kpRankTwoOrbitalTransfer F n heven hζ hn hA H hH hc ψ hψ D ε ft
      exact ⟨f, (match_iff f).mp hmatch⟩
    · have h1 : KPMezoAssumptionOne n 2 0 := by
        intro i hi hle
        have : i = 2 := by omega
        subst i
        exact ⟨hodd.coprime_two_right, by norm_num⟩
      exact kpMatrixPowerTransfer h1 (by decide)
        ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec) hn K H D ft
  intro f hfmatch ν _ η _ s hs
  have hm := (match_iff f).mpr hfmatch
  let p := projection G
  have hp : Continuous p := D.continuous_projection
  let μ := ν.map p
  change μ = s • η at hs
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_map ν p hp (projection_surjective G)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection G D hn)).2
  intro Wt W _ _ _ _ τt τ lift ht h
  obtain ⟨θ, hθ, loc⟩ := characterLocalIntegrability F 2 τ h lift.2.2.1
  have val (x) (hx : IsRegularSemisimple x) : HasCharacterValue τ h x (θ x) :=
    hθ.hasCharacterValue (loc x hx)
  obtain ⟨Θ, hΘ, valt, -⟩ := kpCharacterLocalIntegrability F n hζ hn hA H (.inr hH)
    2 (by decide) 0 hc ψ hψ D Wt τt ht lift.1
  have hf : Integrable (fun x => θ x * f x) μ := by
    simpa only [smul_eq_mul] using (hθ μ).1.integrable_smul_right_of_hasCompactSupport
      f.continuous f.hasCompactSupport
  have hft : Integrable (fun x => ft x * Θ x) ν := by
    simpa only [smul_eq_mul] using (hΘ ν).1.integrable_smul_left_of_hasCompactSupport
      (𝕜 := ℂ) ft.continuous ft.hasCompactSupport
  let d : ℂ := kpCharacterLiftConstant F 2 n 0
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F 2 n 0).ne'
  have e : d * (∫ u, ft u * Θ u ∂ν) =
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ 2 * ∫ x, θ x * f x ∂μ := by
    refine RankTwoMatching.integral_transfer hn K H ε kpWeylTorusPowerIntegral hζ hp.measurable ν
      f θ ft Θ d hf hft hm ?_ ?_ ?_ ?_
    · intro t hreg u
      exact (val _ (isRegularSemisimple_conj hreg u)).unique ((val _ hreg).conjugate u)
    · intro δ hδ u z
      have hr : IsRegularSemisimple (projection G (inl G z * (u⁻¹ * δ * u))) := by
        rw [map_mul, projection_inl, one_mul, map_mul, map_mul, map_inv]
        exact isRegularSemisimple_conj hδ _
      exact (valt _ hr).unique (hasCharacterValue_mul_left_of_scalar
        ((valt _ hδ).conjugate u) (lift.2.1 z))
    · intro δ hδ hno
      apply hasCharacterValue_eq_zero_of_not_good ε lift.2.1 (valt δ hδ)
      intro hg
      obtain ⟨x, hx⟩ := rankTwo_good_regular_power kpGoodRegularSupport F n hζ hn hA H (.inr hH) hc ψ hψ δ hδ hg
      exact hno ⟨x, hx.symm⟩
    · intro x hx
      obtain ⟨_, _, rel⟩ := lift.2.2.2
      obtain ⟨b, B, hb, hB, he⟩ := rel x hx
      have hr : IsRegularSemisimple (projection G (kpTwistedStarMap hn K H 0 x)) := by
        rw [projection_kpTwistedStarMap]; exact hx
      rw [(valt _ hr).unique hb, he, mul_inv_cancel_left₀ hd]
      apply finsum_congr
      intro t
      apply finsum_congr
      intro heq
      have hreg : IsRegularSemisimple (t ^ n) := heq.symm ▸ hx
      rw [(hB t heq).unique (val _ (rankTwo_regular_of_power hreg))]
  have hscale : Character.distribution μ τ h f = (s : ℂ) * Character.distribution η τ h f := by
    rw [← distribution_smul_measure η τ h s f]
    congr 2
  have hprod : (∫ x, θ x * f x ∂μ) = Character.distribution μ τ h f := by
    rw [(hθ μ).2 f]
    simp only [mul_comm]
  rw [hprod, hscale] at e
  rw [(hΘ ν).2 ft, map_smul, smul_eq_mul, kpMatchedTraceScale, mul_assoc, mul_assoc,
    ← e, inv_mul_cancel_left₀ hd]

end Langlands.KazhdanPatterson
