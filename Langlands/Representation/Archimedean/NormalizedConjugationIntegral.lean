import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartIntegral
import Langlands.Representation.Archimedean.HarishChandraRealCoordinateCasimir
import Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction
import Batteries.Tactic.OpenPrivate

/-! # Integral identities in density-normalized conjugation coordinates -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis

open private contDiffOn_inv_density from Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization

variable {E O Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (O × Z)] [BorelSpace (O × Z)]


set_option maxHeartbeats 1300000 in
/-- The pullback of a smooth Haar representative in a chart with the right
coordinate density removed. The same positive scalar works on all tests. -/
theorem IsSmoothHaarRepresentativeOn.exists_normalizedConjugationIntegral
    [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]
    (a : G) (e : OpenPartialHomeomorph (O × Z) G)
    (hx : e.target ⊆ (extChartAt I a).source)
    (he : ContMDiffOn 𝓘(ℝ, O × Z) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, O × Z) ∞ e.symm e.target) (hn : e.source.Nonempty)
    (L : (O × Z) ≃L[ℝ] E) (σ : Measure (O × Z)) [σ.IsAddHaarMeasure]
    {φ : O × Z → G} (hφ : ContMDiff 𝓘(ℝ, O × Z) I ∞ φ) (hφe : EqOn φ e e.source)
    (had : ∀ g : G, |(groupTangentConjugation I g : E →L[ℝ] E).det| = 1)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    (hρ : ContDiffOn ℝ ∞ (rightCoordinateDensity I L φ) (localCoordinateDomain I a e))
    (hpos : ∀ p ∈ localCoordinateDomain I a e, 0 < rightCoordinateDensity I L φ p)
    {s : Set G} (ho : IsOpen s) {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D s θ) :
    ∃ c : ℝ, 0 < c ∧ HasTestIntegralOn σ
      (normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos)
      (φ ⁻¹' s) (fun p => c • θ (φ p)) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  obtain ⟨c, hc, hμ⟩ := exists_haar_restrict_eq_smul_rightCoordinateMeasure I L σ μ e
    hφ hφe he hs hn had
  refine ⟨c, hc, ?_⟩
  intro f hf
  let ρ := rightCoordinateDensity I L φ
  let u := localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos) f
  let g := ofRealLocalCoordinates I a e hs u
  have hΩ := coe_localCoordinateDomain_eq_source I a e hx
  have hsub : tsupport (u : O × Z → ℝ) ⊆ tsupport f := tsupport_mul_subset_left
  have hg : tsupport (g : G → ℂ) ⊆ s ∩ e.target := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := tsupport_ofRealLocalCoordinates_subset I a e hx hs u hy
    have hm : p ∈ e.source := hΩ ▸ u.tsupport_subset hp
    exact ⟨hφe hm ▸ (show φ p ∈ s from hf (hsub hp)), e.map_source hm⟩
  let w (y : G) := g.val y * θ y
  have hw : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ s
    · exact g.contMDiff.continuous.continuousAt.mul (hθ.1.continuousOn.continuousAt (ho.mem_nhds hy))
    · have hnot : y ∈ (tsupport (g : G → ℂ))ᶜ := fun h => hy (hg h).1
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport (f := (g : G → ℂ))).isOpen_compl.mem_nhds hnot] with z hz
      simp [w, image_eq_zero_of_notMem_tsupport hz]
  have hzero (y : G) (hy : y ∉ e.target) : w y = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := (g : G → ℂ)) (fun h => hy (hg h).2)
    simp [w, h]
  have hρC : Continuous ρ :=
    (contDiff_continuousLinearMap_det.comp
      (contDiff_const.clm_comp (contDiff_rightCoordinateDerivative I hφ))).continuous.abs
  change D g = _
  calc
    _ = ∫ y, w y ∂μ := (hθ.2.2 g (hg.trans inter_subset_left)).2
    _ = ∫ y in e.target, w y ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = c • ∫ p in e.source, ρ p • w (φ p) ∂σ := by
      rw [hμ, integral_smul_nnreal_measure, rightCoordinateMeasure,
        integral_map_of_stronglyMeasurable hφ.continuous.measurable hw.stronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hρC.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ρ, rightCoordinateDensity, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = _ := by
      have hz : ∀ p ∉ e.source, (f p : ℂ) * ((c : ℝ) • θ (φ p)) = 0 := by
        intro p hp
        have hm : p ∉ localCoordinateDomain I a e := by rwa [← hΩ] at hp
        simp [show f p = 0 from f.zero_on_compl hm]
      rw [NNReal.smul_def, ← integral_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro p hp
      have hgp : g.val (φ p) = (u p : ℂ) := by
        rw [hφe hp]; exact ofRealLocalCoordinates_apply I a e hx hs u hp
      have hn : (ρ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos p (by rwa [← hΩ] at hp)).ne'
      change _ • (ρ p • (g.val (φ p) * θ (φ p))) = _
      rw [hgp, show u p = f p * (ρ p)⁻¹ from rfl]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp

section Orbit

variable [MeasurableSpace Z] [BorelSpace Z] {d : ℕ}

/-- Put the orbit coordinates first, using the given linear orbit chart. -/
def orbitSliceLinearEquiv (k : (Fin d → ℝ) ≃L[ℝ] O) :
    (Z × (Fin d → ℝ)) ≃L[ℝ] (O × Z) :=
  (ContinuousLinearEquiv.prodComm ℝ Z (Fin d → ℝ)).trans
    (k.prodCongr (ContinuousLinearEquiv.refl ℝ Z))

omit [FiniteDimensional ℝ O] in
/-- Recover a slice integral on any patch over which the coordinate formula
holds and the density is constant in the orbit direction. -/
theorem hasTestIntegralOn_of_orbitSliceLinearEquiv
    {Ω : Opens (O × Z)} {U : Opens Z} {V : Opens (Fin d → ℝ)}
    (hV : (V : Set (Fin d → ℝ)).Nonempty)
    (k : (Fin d → ℝ) ≃L[ℝ] O) (ν : Measure Z) [ν.IsAddHaarMeasure]
    {C : 𝓓'(Ω, ℂ)} {S : 𝓓'(U, ℂ)}
    {J : 𝓓(productTestDomain U V, ℝ) →L[ℝ] 𝓓(Ω, ℝ)}
    (hJ : ∀ f z t, J f (k t, z) = f (z, t))
    (hS : ∀ f, C (J f) = S (productFiberIntegralTest volume f))
    {A : Set (O × Z)} {w : O × Z → ℂ}
    (hC : HasTestIntegralOn ((ν.prod volume).map (orbitSliceLinearEquiv k)) C A w)
    {s : Set Z} {v : Z → ℂ}
    (hw : ∀ p ∈ Ω, p.2 ∈ s → p ∈ A ∧ w p = v p.2) :
    HasTestIntegralOn ν S s v := by
  intro f hf
  obtain ⟨x, hx⟩ := hV
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest (V := V) volume hx
  let g := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) f
  have hg (z : Z) (t : Fin d → ℝ) : g (z, t) = χ t * f z := rfl
  have hInt : productFiberIntegralTest volume g = f := by
    ext z
    rw [productFiberIntegralTest_apply]
    simp_rw [hg z]
    rw [integral_mul_const, hχ, one_mul]
  have hsupp : tsupport (J g) ⊆ Prod.snd ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage continuous_snd)
    rintro ⟨o, z⟩ hp
    obtain ⟨t, rfl⟩ := k.surjective o
    by_contra hn
    apply hp
    rw [hJ, hg, image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f from hn), mul_zero]
  have hreg (p : O × Z) (hp : p ∈ tsupport (J g)) :=
    hw p ((J g).tsupport_subset hp) (hf (hsupp hp))
  let B : (Z × (Fin d → ℝ)) ≃L[ℝ] (O × Z) := orbitSliceLinearEquiv k
  calc
    S f = C (J g) := by rw [hS, hInt]
    _ = ∫ p, (J g p : ℂ) * w p ∂(ν.prod volume).map B := hC _ fun p hp => (hreg p hp).1
    _ = ∫ p, (J g (B p) : ℂ) * w (B p) ∂ν.prod volume :=
      B.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _
    _ = ∫ p : Z × (Fin d → ℝ), ((f p.1 : ℂ) * v p.1) * (χ p.2 : ℂ) ∂ν.prod volume := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hB : B p = (k p.2, p.1) := rfl
      have hw' : (J g (B p) : ℂ) * w (B p) = (J g (B p) : ℂ) * v p.1 := by
        by_cases hp : B p ∈ tsupport (J g)
        · rw [(hreg _ hp).2, hB]
        · simp [image_eq_zero_of_notMem_tsupport hp]
      dsimp only
      rw [hw', hB, hJ, hg, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_prod_mul (fun z => (f z : ℂ) * v z) (fun t => (χ t : ℂ)),
        integral_complex_ofReal, hχ, Complex.ofReal_one, mul_one]

end Orbit

end Langlands.Archimedean
