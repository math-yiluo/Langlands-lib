import Langlands.BaseChange.Unitary.CyclicProductClassMatching
import Langlands.BaseChange.Unitary.CompactConjugationSeparationProof
import Langlands.BaseChange.Unitary.SimilitudeCyclicCompactConvolution
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # From pushforward matching to orbital integrals in cyclic coordinates -/

noncomputable section

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {m : ℕ} (μ : Measure G) [μ.IsHaarMeasure]

private def compactFiberIntegral (Φ : C_c((Fin (m + 1) → G), ℂ)) : C_c(G, ℂ) := by
  let F (p : G × (Fin m → G)) := Φ (splitProductFiberChart m p)
  let ν := Measure.pi fun _ : Fin m => μ
  have hc : Continuous F := Φ.continuous.comp (splitProductFiberChart m).continuous
  have hs : HasCompactSupport F := Φ.hasCompactSupport.comp_homeomorph (splitProductFiberChart m)
  let S := Prod.snd '' tsupport F
  have hS : IsCompact S := hs.image continuous_snd
  refine ⟨⟨splitFiberIntegral μ Φ, ?_⟩, ?_⟩
  · have he (x : G) : (∫ w, F (x, w) ∂ν) = ∫ w in S, F (x, w) ∂ν := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
      by_contra hn
      exact hw ⟨(x, w), subset_tsupport F hn, rfl⟩
    change Continuous fun x => ∫ w, F (x, w) ∂ν
    simp_rw [he]
    exact continuous_parametric_integral_of_continuous (by simpa only [Function.uncurry_def] using hc) hS
  · refine HasCompactSupport.of_support_subset_isCompact (hs.image continuous_fst) fun x hx => ?_
    by_contra hn
    apply hx
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun w => ?_
    change F (x, w) = 0
    by_contra hw
    exact hn ⟨(x, w), subset_tsupport F hw, rfl⟩

private theorem integral_compactFiberIntegral (Φ : C_c((Fin (m + 1) → G), ℂ)) (q : C_c(G, ℂ)) :
    (∫ y, compactFiberIntegral μ Φ y * q y ∂μ) =
      ∫ x, Φ x * q (List.ofFn x).prod ∂Measure.pi (fun _ : Fin (m + 1) => μ) := by
  let e := (splitProductFiberChart (G := G) m).toMeasurableEquiv
  let ν := Measure.pi fun _ : Fin m => μ
  let η := Measure.pi fun _ : Fin (m + 1) => μ
  let F (x : Fin (m + 1) → G) := Φ x * q (List.ofFn x).prod
  have hc : Continuous F := Φ.continuous.mul
    (q.continuous.comp (continuous_fst.comp (splitProductFiberChart m).symm.continuous))
  have hs : HasCompactSupport F := Φ.hasCompactSupport.mul_right
    (f' := fun x => q (List.ofFn x).prod)
  have hm : MeasurePreserving e (μ.prod ν) η := measurePreserving_splitProductFiberChart μ m
  have hi := (hm.integrable_comp_emb e.measurableEmbedding).mpr
    (hc.integrable_of_hasCompactSupport hs)
  symm
  calc
    _ = ∫ p, F (e p) ∂μ.prod ν := (hm.integral_comp e.measurableEmbedding F).symm
    _ = ∫ y, ∫ w, F (e (y, w)) ∂ν ∂μ := integral_prod _ hi
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change _ = (∫ w, Φ (e (y, w)) ∂ν) * q y
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      have h : (List.ofFn (e (y, w))).prod = y :=
        congrArg Prod.fst ((splitProductFiberChart (G := G) m).symm_apply_apply (y, w))
      dsimp only [F]
      rw [h]

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (j : K →* G) (hj : Continuous j)
    (horb : ∀ x y : G, ∃ k : K, y⁻¹ * x * y = (j k)⁻¹ * x * j k)

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
include hj horb in
private theorem compact_orbit_embedding (b : G) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) b id) := by
  apply isClosedEmbedding_twistedOrbitFunction_id _ continuous_id
  have he : Set.range (fun x : G => twistedConj (MonoidHom.id G) x b) =
      Set.range (fun k : K => (j k)⁻¹ * b * j k) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := horb b x
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨j k, rfl⟩
  rw [he]
  exact (isCompact_range (by fun_prop)).isClosed

variable [μ.IsMulRightInvariant]

include hj horb in
private theorem ordinary_orbital_congr (ρ : Measure K) [ρ.IsMulLeftInvariant]
    [IsProbabilityMeasure ρ] (f g : C_c(G, ℂ))
    (hfg : ∀ q : C_c(G, ℂ), (∀ x y : G, q (y⁻¹ * x * y) = q x) →
      (∫ x, f x * q x ∂μ) = ∫ x, g x * q x ∂μ) (b : G)
    {μZ : Measure (twistedCentralizer (MonoidHom.id G) b)} [μZ.IsMulRightInvariant]
    {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) b))}
    (hν : IsCompatible _ μ μZ ν) :
    twistedOrbitalIntegral (MonoidHom.id G) b ν f =
      twistedOrbitalIntegral (MonoidHom.id G) b ν g := by
  let Z := twistedCentralizer (MonoidHom.id G) b
  let U := twistedOrbitFunction (MonoidHom.id G) b id
  have he : IsClosedEmbedding U := compact_orbit_embedding j hj horb b
  let : ν.Regular := hν.regular
  let : IsFiniteMeasureOnCompacts (Measure.map U ν) := by
    refine ⟨fun s hs => ?_⟩
    rw [Measure.map_apply he.continuous.measurable hs.measurableSet]
    exact (he.isCompact_preimage hs).measure_lt_top
  have hm (k : K) : MeasurePreserving (fun x => (j k)⁻¹ * x * j k)
      (Measure.map U ν) (Measure.map U ν) := by
    refine ⟨by fun_prop, ?_⟩
    have heq : (fun x => (j k)⁻¹ * x * j k) ∘ U = U ∘ rightTranslate Z (j k) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change (j k)⁻¹ * (x⁻¹ * b * x) * j k = (x * j k)⁻¹ * b * (x * j k)
        simp [mul_assoc]
    rw [Measure.map_map (by fun_prop) he.continuous.measurable, heq,
      ← Measure.map_map he.continuous.measurable (hν.right_invariant _).measurable,
      (hν.right_invariant _).map_eq]
  have hh := (compactConjugationSeparation μ ρ j hj horb f g hfg).2 (Measure.map U ν) hm
  rw [integral_map he.continuous.measurable.aemeasurable (f := fun x => f x)
      f.continuous.aestronglyMeasurable,
    integral_map he.continuous.measurable.aemeasurable (f := fun x => g x)
      g.continuous.aestronglyMeasurable] at hh
  have hU (a : C_c(G, ℂ)) : twistedOrbitFunction (MonoidHom.id G) b a = fun x => a (U x) := by
    funext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, hU f, hU g]
  exact hh

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

omit [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H] in
private theorem compatible_scale (C : Subgroup H) {η : Measure H} {μC : Measure C}
    [μC.IsMulRightInvariant] {ν : Measure (LeftQuotient C)} (hν : IsCompatible C η μC ν)
    {c : ℝ≥0} (hc : c ≠ 0) : IsCompatible C (c • η) μC (c • ν) := by
  let : ν.Regular := hν.regular
  refine ⟨?_, Measure.Regular.smul ENNReal.coe_ne_top, ?_, ?_, ?_⟩
  · intro hz
    have he := congrArg (fun t : Measure (LeftQuotient C) => c⁻¹ • t) hz
    simp only [inv_smul_smul₀ hc, smul_zero] at he
    exact hν.nonzero he
  · intro x
    have hx := hν.right_invariant x
    exact ⟨hx.measurable, by rw [Measure.map_smul c hx.measurable.aemeasurable, hx.map_eq]⟩
  · exact fun f hf hs => (hν.averaging_integrable f hf hs).smul_measure_nnreal
  · intro f hf hs
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, hν.integral_formula f hf hs]

omit [T2Space G] [μ.IsMulRightInvariant] [T2Space H] [SecondCountableTopology H]
  [LocallyCompactSpace H] in
private theorem scale_cyclic_chart (η : Measure H) [η.IsHaarMeasure]
    (κ : H ≃ₜ* (Fin (m + 1) → G)) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ MeasurePreserving κ (c • η) (Measure.pi fun _ : Fin (m + 1) => μ) := by
  let π := Measure.pi fun _ : Fin (m + 1) => μ
  let : (Measure.map κ η).IsHaarMeasure := κ.isHaarMeasure_map η
  refine ⟨Measure.haarScalarFactor π (Measure.map κ η),
    (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne', κ.continuous.measurable, ?_⟩
  have hm : Measurable κ := κ.continuous.measurable
  rw [Measure.map_smul _ hm.aemeasurable]
  exact (Measure.isMulLeftInvariant_eq_smul π (Measure.map κ η)).symm

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem orbital_smul (b : G)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) b)))
    (f : C_c(G, ℂ)) (c : ℝ≥0) :
    twistedOrbitalIntegral (MonoidHom.id G) b ν ⇑(c • f) =
      c • twistedOrbitalIntegral (MonoidHom.id G) b ν f := by
  have he : twistedOrbitFunction (MonoidHom.id G) b ⇑(c • f) =
      fun x => c • twistedOrbitFunction (MonoidHom.id G) b f x := by
    funext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, he]
  simp only [NNReal.smul_def, integral_smul]

set_option maxHeartbeats 800000 in
/-- The quotient measure and the pairing scale by the same Haar scalar. -/
theorem cyclicProductClassMatching : CyclicProductClassMatching := by
  intro G H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ η _ _ ρ _ _
    j hj horb m κ σ hshift hwrap hσ f φ hmatch δ
  dsimp only
  intro μC _ _ μZ _ _ νC νZ hC hZ he
  let β := (List.ofFn (κ δ)).prod
  obtain ⟨c, hc, hκ⟩ := scale_cyclic_chart μ η κ
  let Φ : C_c((Fin (m + 1) → G), ℂ) :=
    ⟨⟨fun x => φ (κ.symm x), φ.continuous.comp κ.symm.continuous⟩,
      φ.hasCompactSupport.comp_homeomorph κ.symm.toHomeomorph⟩
  have hΦ (x : H) : Φ (κ x) = φ x := congrArg φ (κ.symm_apply_apply x)
  have hpair (q : C_c(G, ℂ)) (hq : ∀ x y, q (y⁻¹ * x * y) = q x) :
      (∫ x, (c • f) x * q x ∂μ) = ∫ y, compactFiberIntegral μ Φ y * q y ∂μ := by
    rw [integral_compactFiberIntegral, ← hκ.integral_comp
      κ.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    simp only [CompactlySupportedContinuousMap.smul_apply, smul_mul_assoc, NNReal.smul_def, integral_smul,
      hmatch q hq, hΦ, integral_smul_nnreal_measure]
  have hbase := ordinary_orbital_congr μ j hj horb ρ (c • f) (compactFiberIntegral μ Φ)
    hpair β hZ
  rw [orbital_smul] at hbase
  have ht := cyclicProductOrbitalIntegral_eq_splitFiberIntegral κ σ (MonoidHom.id G)
    hshift hwrap δ hσ continuous_id hκ (compatible_scale _ hC hc) hZ he
    (compact_orbit_embedding j hj horb β) Φ Φ.continuous Φ.hasCompactSupport
  simp only [hΦ] at ht
  have hs : c • twistedOrbitalIntegral σ δ νC φ =
      c • twistedOrbitalIntegral (MonoidHom.id G) β νZ f := by
    rw [hbase]
    unfold twistedOrbitalIntegral at ht ⊢
    rw [integral_smul_nnreal_measure] at ht
    exact ht
  simpa only [inv_smul_smul₀ hc] using congrArg (fun z : ℂ => c⁻¹ • z) hs

end Langlands.BaseChange.Unitary
