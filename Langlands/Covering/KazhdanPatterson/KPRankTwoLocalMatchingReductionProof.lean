import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalMatchingReduction
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftCharacters
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.LeviClassSystem

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange
open NormalizedTwoCocycle.Extension (projection projection_inl inl projection_surjective)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open scoped Classical
attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 2600000 in
theorem kpRankTwoLocalMatchingReduction : KPRankTwoLocalMatchingReductionStatement := by
  intro transfer support power F _ _ _ _ _ n _ heven hζ hn hA H hH hc ψ hψ K G D ε W Wt _ _ _ _ τ τt lift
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
  intro μ _ μt _ h ht
  let p := projection G
  have hp : Continuous p := D.continuous_projection
  let ν := μt.map p
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_map μt p hp (projection_surjective G)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection G D hn)).2
  let a := Measure.haarScalarFactor μ ν
  have ha : 0 < a := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hμ : μ = a • ν := Measure.isMulLeftInvariant_eq_smul _ _
  let d : ℂ := LocalField.residueNormalizedAbsoluteValue F (n : F)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hn).ne'
  have hcst : (kpCharacterLiftConstant F 2 n 0 : ℂ) = d := by
    have he : kpCenterDegree 2 n 0 = 1 := by norm_num [kpCenterDegree, Int.gcd]
    norm_num [d, kpCharacterLiftConstant, he, kpLocalDegreeFactor]
  refine ⟨(a : ℝ) / d, div_ne_zero (Complex.ofReal_ne_zero.mpr (by exact_mod_cast ha.ne')) hd, ?_⟩
  intro ft
  obtain ⟨f, hm⟩ := transfer F n heven hζ hn hA H hH hc ψ hψ D ε ft
  refine ⟨f, hm, ?_⟩
  obtain ⟨θ, hθ, loc⟩ := characterLocalIntegrability F 2 τ h lift.2.2.1
  have val (x) (hx : IsRegularSemisimple x) : HasCharacterValue τ h x (θ x) :=
    hθ.hasCharacterValue (loc x hx)
  obtain ⟨Θ, hΘ, valt, -⟩ := kpCharacterLocalIntegrability F n hζ hn hA H (.inr hH)
    2 (by decide) 0 hc ψ hψ D Wt τt ht lift.1
  have hf : Integrable (fun x => θ x * f x) ν := by
    simpa only [smul_eq_mul] using (hθ ν).1.integrable_smul_right_of_hasCompactSupport
      f.continuous f.hasCompactSupport
  have hft : Integrable (fun x => ft x * Θ x) μt := by
    simpa only [smul_eq_mul] using (hΘ μt).1.integrable_smul_left_of_hasCompactSupport
      (𝕜 := ℂ) ft.continuous ft.hasCompactSupport
  have e : d * (∫ u, ft u * Θ u ∂μt) = d ^ 2 * ∫ x, θ x * f x ∂ν := by
    refine RankTwoMatching.integral_transfer hn K H ε power hζ hp.measurable μt f θ ft Θ d
      hf hft hm ?_ ?_ ?_ ?_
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
      obtain ⟨x, hx⟩ := rankTwo_good_regular_power support F n hζ hn hA H (.inr hH) hc ψ hψ δ hδ hg
      exact hno ⟨x, hx.symm⟩
    · intro x hx
      obtain ⟨_, _, rel⟩ := lift.2.2.2
      obtain ⟨b, B, hb, hB, he⟩ := rel x hx
      have hr : IsRegularSemisimple (projection G (kpTwistedStarMap hn K H 0 x)) := by
        rw [projection_kpTwistedStarMap]; exact hx
      rw [hcst] at he
      rw [(valt _ hr).unique hb, he, mul_inv_cancel_left₀ hd]
      apply finsum_congr
      intro t
      apply finsum_congr
      intro heq
      have hreg : IsRegularSemisimple (t ^ n) := heq.symm ▸ hx
      rw [(hB t heq).unique (val _ (rankTwo_regular_of_power hreg))]
  rw [(hθ μ).2 f, (hΘ μt).2 ft, hμ, integral_smul_nnreal_measure]
  have hprod : (∫ x, f x * θ x ∂ν) = ∫ x, θ x * f x ∂ν := by simp only [mul_comm]
  rw [hprod, NNReal.smul_def, Complex.real_smul]
  have e' := mul_left_cancel₀ hd (show d * (∫ u, ft u * Θ u ∂μt) =
      d * (d * ∫ x, θ x * f x ∂ν) by rw [e, sq, mul_assoc])
  rw [e', ← mul_assoc, div_mul_cancel₀ _ hd]

end Langlands.KazhdanPatterson
