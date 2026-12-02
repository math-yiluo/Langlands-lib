import Langlands.Analysis.HilbertSchmidtIdealProof
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.Analysis

open OperatorIdeals Langlands.Archimedean

universe uG uD uE uS uA

section Haar

variable {G : Type uG} {D : Type uD} {A : Type uA}
  [Group G] [Group D] [Group A]
  [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace A]
  [IsTopologicalGroup G] [IsTopologicalGroup D] [IsTopologicalGroup A]
  [LocallyCompactSpace G] [LocallyCompactSpace D]
  [SecondCountableTopology G] [SecondCountableTopology D]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace A] [BorelSpace A]

/-- A Haar measure on a product decomposes with any prescribed Haar normalization
on the first factor. -/
theorem exists_second_factor_haar (e : A ≃ₜ* G × D)
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure A) [ν.IsHaarMeasure] :
    ∃ η : Measure D, η.IsHaarMeasure ∧ MeasurePreserving e.symm (μ.prod η) ν := by
  let νp := ν.map e
  let : νp.IsHaarMeasure := e.isHaarMeasure_map ν
  let η₀ : Measure D := Measure.haar
  let c := Measure.haarScalarFactor νp (μ.prod η₀)
  have hmul : νp = c • (μ.prod η₀) :=
    Measure.isMulLeftInvariant_eq_smul νp (μ.prod η₀)
  have hc : c ≠ 0 := fun h => (NeZero.ne νp) (by simpa only [h, zero_smul] using hmul)
  refine ⟨c • η₀, Measure.IsHaarMeasure.nnreal_smul η₀ hc, e.symm.continuous.measurable, ?_⟩
  rw [Measure.prod_smul_right, ← hmul]
  exact MeasurableEquiv.map_map_symm e.symm.toHomeomorph.toMeasurableEquiv

end Haar

section Factors

variable {G : Type uG} {D : Type uD} {A : Type uA}
  [Group G] [Group D] [Group A]
  [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace A]
  [IsTopologicalGroup D]
  [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
  [SecondCountableTopology D] [SecondCountableTopology A]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace A] [BorelSpace A]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S : Type uS} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

variable (e : A ≃ₜ* G × D)
  (π : A →* (S →L[ℂ] S)) (hπn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hπc : ∀ x, Continuous fun a => π a x)
  (σ : G →* (E →L[ℂ] E)) (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
  (hirr : IsTopologicallyIrreducible σ)
  (j : E →L[ℂ] S) (hj : j ≠ 0)
  (hcov : ∀ g x, j (σ g x) = π (e.symm (g, 1)) (j x))
  (μ : Measure G) [SigmaFinite μ] (η : Measure D) [η.IsHaarMeasure]
  (ν : Measure A) (hν : MeasurePreserving e.symm (μ.prod η) ν)

include hν in
omit [SecondCountableTopology A] [T2Space D] [LocallyCompactSpace D]
  [TotallyDisconnectedSpace D] [SigmaFinite μ] in
private theorem integrable_factorIndicator (f : G → ℂ) (hf : Integrable f μ)
    (K : OpenSubgroup D) (hK : IsCompact (K : Set D)) :
    Integrable (fun a : A => f (e a).1 * Hecke.TestFunction.subgroupIndicator K hK (e a).2) ν := by
  refine (hν.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mp ?_
  simpa only [Function.comp_def, e.apply_symm_apply] using
    hf.mul_prod (HarmonicAnalysis.SchwartzBruhat.integrable (Hecke.TestFunction.subgroupIndicator K hK) η)

include hσn hirr in
omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem exists_leftInverse_of_irreducible (τ : G →* (S →L[ℂ] S))
    (hτ : ∀ g x, ‖τ g x‖ = ‖x‖)
    (J : boundedIntertwiners σ τ) (hJ : J.val ≠ 0) :
    ∃ L : S →L[ℂ] E, L ∘L J.val = ContinuousLinearMap.id ℂ E := by
  have hσi g := (LinearMap.norm_map_iff_inner_map_map (σ g)).mp (hσn g)
  have hτi g := (LinearMap.norm_map_iff_inner_map_map (τ g)).mp (hτ g)
  have hadj := adjoint_mem_boundedIntertwiners σ τ hσi hτi J
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute σ hσi hirr
    (J.val.adjoint ∘L J.val) fun g =>
      ContinuousLinearMap.ext fun x => by
        change J.val.adjoint (J.val (σ g x)) = σ g (J.val.adjoint (J.val x))
        rw [J.property g x, hadj g (J.val x)]
  have hc0 : c ≠ 0 := by
    intro hz
    apply hJ
    exact ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp (by simp [hc, hz])
  refine ⟨c⁻¹ • J.val.adjoint, ?_⟩
  ext1 x
  change c⁻¹ • (J.val.adjoint ∘L J.val) x = x
  simp only [hc, smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- Hilbert–Schmidt operators for product tests with compact open second factor
give Hilbert–Schmidt operators in the irreducible first-factor representation
embedded in the original action. -/
def IntegratedFactorHilbertSchmidtStatement
    {G : Type uG} {D : Type uD} {A : Type uA} [Group G] [Group D] [Group A] [TopologicalSpace G]
    [TopologicalSpace D] [TopologicalSpace A] [IsTopologicalGroup D] [T2Space D]
    [LocallyCompactSpace D] [TotallyDisconnectedSpace D] [SecondCountableTopology D]
    [SecondCountableTopology A] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D]
    [BorelSpace D] [MeasurableSpace A] [BorelSpace A] {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : Type uS} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [CompleteSpace S] (e : A ≃ₜ* G × D) (π : A →* (S →L[ℂ] S))
    (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x) (σ : G →* (E →L[ℂ] E))
    (hσn : ∀ g x, ‖σ g x‖ = ‖x‖) (j : E →L[ℂ] S) (μ : Measure G) [SigmaFinite μ] (η : Measure D)
    [η.IsHaarMeasure] (ν : Measure A) (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ)
    (f : G → ℂ) (hf : Integrable f μ) : Prop :=
  IsTopologicallyIrreducible σ → j ≠ 0 →
    (∀ g x, j (σ g x) = π (e.symm (g, 1)) (j x)) →
    MeasurePreserving e.symm (μ.prod η) ν →
    (∀ (K : OpenSubgroup D) (hK : IsCompact (K : Set D)),
      let w : A → ℂ := fun a => f (e a).1 * Hecke.TestFunction.subgroupIndicator K hK (e a).2
      ∀ hw : Integrable w ν, IsHilbertSchmidt
        (integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) w hw)) →
    IsHilbertSchmidt (integratedIsometricAction μ σ hσn hσm f hf)

omit hirr hj hcov hν in
theorem integratedFactorHilbertSchmidt
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ)
    (f : G → ℂ) (hf : Integrable f μ) :
    IntegratedFactorHilbertSchmidtStatement e π hπn hπc σ hσn j μ η ν hσm f hf := by
  intro hirr hj hcov hν hHS
  let π₁ := π.comp (e.symm.toMonoidHom.comp (MonoidHom.inl G D))
  let π₂ := π.comp (e.symm.toMonoidHom.comp (MonoidHom.inr G D))
  have hπ₁n (g : G) := hπn (e.symm (g, (1 : D)))
  have hπ₂n (d : D) := hπn (e.symm ((1 : G), d))
  have hπ₂c (x : S) : Continuous (fun d => π₂ d x) :=
    (hπc x).comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hπ₂m (x : S) : AEStronglyMeasurable (fun d => π₂ d x) η :=
    (hπ₂c x).aestronglyMeasurable
  have hπpair (g : G) (d : D) (x : S) : π (e.symm (g, d)) x = π₁ g (π₂ d x) := by
    change π (e.symm (g, d)) x = (π (e.symm (g, 1)) * π (e.symm (1, d))) x
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hcomm (g : G) (d : D) (x : S) : π₁ g (π₂ d x) = π₂ d (π₁ g x) := by
    rw [← hπpair]
    change π (e.symm (g, d)) x = (π (e.symm (1, d)) * π (e.symm (g, 1))) x
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hex : ∃ x : E, j x ≠ 0 := by
    by_contra! h
    exact hj (ContinuousLinearMap.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  let V := {d : D | ‖π₂ d (j x₀) - j x₀‖ < ‖j x₀‖ / 2}
  have hV : V ∈ 𝓝 (1 : D) := by
    apply (isOpen_lt ((hπ₂c (j x₀)).sub continuous_const).norm continuous_const).mem_nhds
    change ‖π₂ 1 (j x₀) - j x₀‖ < ‖j x₀‖ / 2
    simpa using half_pos (norm_pos_iff.mpr hx₀)
  obtain ⟨K, hK, hKV⟩ := ((Topology.LocallyProfiniteProof.vanDantzig D).mp
    Topology.isLocallyProfinite_of_mathlib).2 V hV
  let b := Hecke.TestFunction.subgroupIndicator K hK
  have hb : Integrable b η := HarmonicAnalysis.SchwartzBruhat.integrable b η
  let B := integratedIsometricAction η π₂ hπ₂n hπ₂m b hb
  have hBint (y : S) : B y = ∫ d in (K : Set D), π₂ d y ∂η := by
    change (∫ d, b d • π₂ d y ∂η) = _
    rw [← integral_indicator K.isOpen.measurableSet]
    apply integral_congr_ae
    exact .of_forall fun d => by
      by_cases hd : d ∈ K <;> simp [b, Hecke.TestFunction.subgroupIndicator_apply, hd]
  have hBne : B (j x₀) ≠ 0 := by
    let ηK := η.restrict (K : Set D)
    let : IsFiniteMeasure ηK := ⟨by simpa [ηK] using hK.measure_lt_top (μ := η)⟩
    have hmass : ηK.real Set.univ = η.real (K : Set D) := by simp [ηK, Measure.real]
    have hpos : 0 < ηK.real Set.univ :=
      hmass ▸ Hecke.HeckeAlgebra.compactOpen_mass_pos η K hK
    have hq : Integrable (fun d => π₂ d (j x₀)) ηK := by
      apply (integrable_const ‖j x₀‖).mono' (hπ₂m (j x₀)).restrict
      exact .of_forall fun d => le_of_eq (hπ₂n d (j x₀))
    have hdiff :
        B (j x₀) - ηK.real Set.univ • j x₀ =
          ∫ d, (π₂ d (j x₀) - j x₀) ∂ηK := by
      rw [integral_sub hq (integrable_const (j x₀)), integral_const, hBint]
    have hbound := norm_integral_le_of_norm_le_const (μ := ηK)
      (C := ‖j x₀‖ / 2) (f := fun d => π₂ d (j x₀) - j x₀)
      ((ae_restrict_iff' K.isOpen.measurableSet).mpr (.of_forall fun d hd => (hKV hd).le))
    intro hz
    rw [← hdiff, hz, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm] at hbound
    exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hx₀)))
      (le_of_mul_le_mul_right hbound hpos)
  have hBcomm (g : G) (x : S) : B (π₁ g x) = π₁ g (B x) := by
    change (∫ d, b d • π₂ d (π₁ g x) ∂η) = π₁ g (∫ d, b d • π₂ d x ∂η)
    rw [← (π₁ g).integral_comp_comm (isometricActionIntegrand_integrable η π₂ hπ₂n hπ₂m b hb x)]
    apply integral_congr_ae
    exact .of_forall fun d => by
      change b d • π₂ d (π₁ g x) = π₁ g (b d • π₂ d x)
      rw [map_smul, hcomm]
  let J : boundedIntertwiners σ π₁ :=
    ⟨B ∘L j, fun g x => by
      change B (j (σ g x)) = π₁ g (B (j x))
      rw [hcov]
      exact hBcomm g (j x)⟩
  have hJ : J.val ≠ 0 := fun hz => hBne (congrArg (fun T : E →L[ℂ] S => T x₀) hz)
  obtain ⟨L, hL⟩ := exists_leftInverse_of_irreducible σ hσn hirr π₁ hπ₁n J hJ
  let w : A → ℂ := fun a => f (e a).1 * b (e a).2
  have hw : Integrable w ν := integrable_factorIndicator e μ η ν hν f hf K hK
  let R := integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) w hw
  let T := integratedIsometricAction μ σ hσn hσm f hf
  have hRT : R ∘L j = J.val ∘L T := by
    ext1 x
    change (∫ a, w a • π a (j x) ∂ν) = J.val (∫ g, f g • σ g x ∂μ)
    rw [← J.val.integral_comp_comm (isometricActionIntegrand_integrable μ σ hσn hσm f hf x)]
    let F : A → S := fun a => w a • π a (j x)
    have hFi : Integrable F ν :=
      isometricActionIntegrand_integrable ν π hπn (fun x => (hπc x).aestronglyMeasurable) w hw (j x)
    change (∫ a, F a ∂ν) = _
    have hEmb := e.symm.toHomeomorph.measurableEmbedding
    rw [← hν.integral_comp hEmb]
    change (∫ p, (F ∘ e.symm) p ∂(μ.prod η)) = _
    rw [integral_prod _ ((hν.integrable_comp_emb hEmb).mpr hFi)]
    apply integral_congr_ae
    exact .of_forall fun g => by
      have hF (d : D) : (F ∘ e.symm) (g, d) = f g • π₁ g (b d • π₂ d (j x)) := by
        simp only [Function.comp_def, F, w, e.apply_symm_apply, hπpair, map_smul, mul_smul]
      simp_rw [hF, integral_smul,
        (π₁ g).integral_comp_comm (isometricActionIntegrand_integrable η π₂ hπ₂n hπ₂m b hb (j x))]
      rw [map_smul, J.property g]
      rfl
  have hfinal : L ∘L R ∘L j = T := by
    rw [hRT, ← ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.id_comp]
  change IsHilbertSchmidt T
  rw [← hfinal]
  exact isHilbertSchmidt_postcomp _ _
    (isHilbertSchmidt_precomp _ _ (hHS K hK hw))

end Factors

end Langlands.Analysis
