import Langlands.Stabilization.Local.Archimedean.RealEpsilonSpectrum

/-! # The spectrum of the compact correction minus the theta difference -/

noncomputable section
open Filter
open scoped SchwartzMap FourierTransform Topology
namespace Langlands.Stabilization.Local.Archimedean
open WeightedReal

universe v e
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type e} [NormedAddCommGroup E] {re : V →+ E} {roots : Set (V →L[ℂ] ℂ)}
  {U : Set E} {F G : V → ℂ}

private lemma product_cons (a : TubeFactor V) (L : List (TubeFactor V)) (z : V) :
    tubeProduct (a :: L) z = a.value z * tubeProduct L z := by simp [tubeProduct]

private lemma product_analytic (L : List (TubeFactor V)) (z : V) :
    AnalyticAt ℂ (tubeProduct L) z := by
  induction L with
  | nil => simp [show tubeProduct ([] : List (TubeFactor V)) = fun _ => 1 by ext; simp [tubeProduct],
      analyticAt_const]
  | cons a L ih =>
    rw [show tubeProduct (a :: L) = fun z => a.value z * tubeProduct L z from funext (product_cons a L)]
    exact ((a.linear.analyticAt z).add analyticAt_const).mul ih

omit [NormedSpace ℂ V] in
private lemma rapid_sub (hf : RapidOnTubes re U F) (hg : RapidOnTubes re U G) :
    RapidOnTubes re U (F - G) := by
  intro K hK hKU N
  obtain ⟨B, hB⟩ := hf K hK hKU N
  obtain ⟨C, hC⟩ := hg K hK hKU N
  refine ⟨B + C, fun z hz => ?_⟩
  rw [Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (hB z hz) (hC z hz))

/-- Each affine factor uses one additional power in the decay estimate. -/
private lemma rapid_product (hf : RapidOnTubes re U F) (L : List (TubeFactor V)) :
    RapidOnTubes re U (fun z => tubeProduct L z * F z) := by
  induction L with
  | nil => simpa [tubeProduct] using hf
  | cons a L ih =>
    intro K hK hKU N
    obtain ⟨C, hC⟩ := ih K hK hKU (N + 1)
    let B := ‖a.linear‖ + ‖a.shift‖
    have hb : 0 ≤ B := by unfold B; positivity
    refine ⟨B * C, fun z hz => ?_⟩
    have ha : ‖a.value z‖ ≤ B * (1 + ‖z‖) := by
      refine (norm_add_le _ _).trans ((add_le_add_left (a.linear.le_opNorm z) _).trans ?_)
      unfold B
      nlinarith [norm_nonneg a.linear, mul_nonneg (norm_nonneg a.shift) (norm_nonneg z)]
    change (1 + ‖z‖) ^ N * ‖tubeProduct (a :: L) z * F z‖ ≤ B * C
    rw [product_cons, mul_assoc, norm_mul (a.value z)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hC z hz) hb)
    rw [pow_succ]
    calc
      _ ≤ (1 + ‖z‖) ^ N * ((B * (1 + ‖z‖)) * ‖tubeProduct L z * F z‖) := by gcongr
      _ = _ := by ring

/-- Use the product of the two denominators on the intersection of the open tubes. -/
private lemma cleared_sub (hf : ClearedTubes re roots F) (hg : ClearedTubes re roots G) :
    ClearedTubes re roots (F - G) := by
  intro K hK
  obtain ⟨U, L, H, ho, hu, hl, ha, hr, he⟩ := hf K hK
  obtain ⟨U', L', H', ho', hu', hl', ha', hr', he'⟩ := hg K hK
  refine ⟨U ∩ U', L ++ L', (fun z => tubeProduct L' z * H z) - (fun z => tubeProduct L z * H' z),
    ho.inter ho', Set.subset_inter hu hu', ?_, ?_, ?_, ?_⟩
  · intro a h
    exact (List.mem_append.mp h).elim (hl a) (hl' a)
  · intro z hz
    exact ((product_analytic L' z).mul (ha z hz.1)).sub
      ((product_analytic L z).mul (ha' z hz.2))
  · exact rapid_sub (re := re)
      (fun s hs hsu => rapid_product hr L' s hs (hsu.trans Set.inter_subset_left))
      (fun s hs hsu => rapid_product hr' L s hs (hsu.trans Set.inter_subset_right))
  · intro z hz h
    have eq : tubeProduct (L ++ L') z = tubeProduct L z * tubeProduct L' z := by simp [tubeProduct]
    rw [eq, mul_ne_zero_iff] at h
    rw [Pi.sub_apply, Pi.sub_apply, he z hz.1 h.1, he' z hz.2 h.2, eq]
    ring

/-- Recover estimates on a tube of holomorphy even if some factors cancel. -/
private lemma cleared_rapid [LocallyCompactSpace E] (div : VerticalDivisionStatement.{v, e})
    (hc : Continuous re) (hf : ClearedTubes re roots F) : RegularTubeDecay re F := by
  intro U ho G hg he K hK hKU N
  obtain ⟨W, L, H, hw, hkw, _, hH, hr, hF⟩ := hf K hK
  have rapid : RapidOnTubes re (U ∩ W) (fun z => tubeProduct L z * G z) := by
    intro S hS hsw n
    obtain ⟨C, hC⟩ := hr S hS (hsw.trans Set.inter_subset_right) n
    refine ⟨C, fun z hz => le_trans ?_ (hC z hz)⟩
    change (1 + ‖z‖) ^ n * ‖tubeProduct L z * G z‖ ≤ _
    -- Only domination by the numerator is needed on the zero set.
    by_cases hp : tubeProduct L z = 0
    · rw [hp, zero_mul, norm_zero, mul_zero]; positivity
    have hz' := hsw hz
    have hol : AnalyticAt ℂ F z := by
      apply ((hH z hz'.2).div (product_analytic L z) hp).congr
      filter_upwards [hc.continuousAt (hw.mem_nhds hz'.2),
        (product_analytic L z).continuousAt.eventually_ne hp] with x hx hne
      rw [Pi.div_apply, hF x hx hne, mul_div_cancel_left₀ _ hne]
    rw [he z hz'.1 hol, hF z hz'.2 hp]
  exact div re hc _ (ho.inter hw) G (fun z hz => hg z hz.1) L rapid K hK
    (Set.subset_inter hKU hkw) N

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {axis : E → V} {Y Y' : E → ℂ}

private lemma spectrum_sub (hf : ClearedSpectrum axis re roots Y)
    (hg : ClearedSpectrum axis re roots Y') : ClearedSpectrum axis re roots (Y - Y') := by
  obtain ⟨F, ⟨φ, hφ, hY⟩, ha, hf⟩ := hf
  obtain ⟨G, ⟨ψ, hψ, hY'⟩, hb, hg⟩ := hg
  refine ⟨F - G, ⟨φ - ψ, fun t => by simp [hφ, hψ], ?_⟩,
    fun t => (ha t).sub (hb t), cleared_sub hf hg⟩
  intro X
  rw [Pi.sub_apply, ← hY, ← hY']
  change (𝓕 (⇑(φ - ψ))) X = (𝓕 (⇑φ)) X - (𝓕 (⇑ψ)) X
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  exact congrArg (fun g : 𝓢(E, ℂ) => g X) (map_sub (SchwartzMap.fourierTransformCLM ℂ) φ ψ)

/-- The height spectrum of real epsilon with the tube estimates of MW IX.8.3 (2). -/
theorem realEpsilonSpectrum : RealEpsilonSpectrumStatement := by
  intro div A C W _ _ D E _ _ _ _ _ V _ _ axis re hc roots Y hcompact hI hJ h f
  obtain ⟨H, hH, ha, hr⟩ := hcompact (D.correction h f) (h f).choose_spec.1
  have hcpt : ClearedSpectrum axis re roots (fun X => Y X (D.correction h f)) := by
    refine ⟨H, hH, fun t => ha _, fun K _ => ⟨Set.univ, [], H, isOpen_univ, Set.subset_univ K,
      by simp, fun z _ => ha z, hr, ?_⟩⟩
    simp [tubeProduct]
  -- The theta defect is the endoscopic term minus the ordinary term.
  obtain ⟨F, ⟨φ, hφ, hY⟩, hf, hclear⟩ := spectrum_sub hcpt (spectrum_sub (hJ f) (hI f))
  refine ⟨𝓕 φ, F, ?_, ?_, hf, hclear, cleared_rapid div hc hclear⟩
  · intro X
    rw [SchwartzMap.fourier_coe]
    change heightCoefficient φ X = _
    simpa only [RealKData.epsilon, RealKData.thetaDefect, LinearMap.sub_apply, map_sub,
      Pi.sub_apply] using hY X
  · intro t
    rw [FourierTransform.fourierInv_fourier_eq, hφ]

end Langlands.Stabilization.Local.Archimedean
