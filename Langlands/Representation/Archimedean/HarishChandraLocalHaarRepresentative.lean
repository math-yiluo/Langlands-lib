import Langlands.Representation.Archimedean.HarishChandraDistributionUniqueness
import Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # From local Haar representatives to the regular character -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [MeasurableSpace G]
  (μ : Measure G)

local notation "Test" => ManifoldTestFunction I G

/-- A locally integrable density representing a functional on all tests
supported in the given set. -/
def IsLocalHaarRepresentativeOn (D : Test →ₗ[ℂ] ℂ) (U : Set G) (η : G → ℂ) : Prop :=
  LocallyIntegrableOn η U μ ∧ ∀ f : Test, tsupport (f : G → ℂ) ⊆ U →
    Integrable (fun y => (f : G → ℂ) y * η y) μ ∧ D f = ∫ y, (f : G → ℂ) y * η y ∂μ

theorem IsLocalHaarRepresentativeOn.mono {D : Test →ₗ[ℂ] ℂ} {U V : Set G} {η : G → ℂ}
    (hη : IsLocalHaarRepresentativeOn I μ D U η) (hVU : V ⊆ U) :
    IsLocalHaarRepresentativeOn I μ D V η :=
  ⟨hη.1.mono_set hVU, fun f hf => hη.2 f (hf.trans hVU)⟩

theorem IsLocalHaarRepresentativeOn.congr {D : Test →ₗ[ℂ] ℂ} {U : Set G} {η θ : G → ℂ}
    (hη : IsLocalHaarRepresentativeOn I μ D U η) (hU : MeasurableSet U)
    (h : η =ᵐ[μ.restrict U] θ) :
    IsLocalHaarRepresentativeOn I μ D U θ := by
  refine ⟨hη.1.congr h, fun f hf => ?_⟩
  have heq : (fun y => (f : G → ℂ) y * η y) =ᵐ[μ] fun y => (f : G → ℂ) y * θ y := by
    filter_upwards [(ae_restrict_iff' hU).mp h] with y hy
    by_cases hmem : y ∈ U
    · rw [hy hmem]
    · have hzero : (f : G → ℂ) y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hmem (hf hz))
      rw [hzero, zero_mul, zero_mul]
  exact ⟨(hη.2 f hf).1.congr heq, (hη.2 f hf).2.trans (integral_congr_ae heq)⟩

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [BorelSpace G]

private theorem ae_eq_of_localHaarRepresentatives [IsManifold I ∞ G]
    {D : Test →ₗ[ℂ] ℂ} {U : Set G} (hU : IsOpen U) {η θ : G → ℂ}
    (hη : IsLocalHaarRepresentativeOn I μ D U η) (hθ : IsLocalHaarRepresentativeOn I μ D U θ) :
    ∀ᵐ y ∂μ, y ∈ U → η y = θ y := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have h := hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I (hη.1.sub hθ.1)
  have hz : ∀ᵐ y ∂μ, y ∈ U → (η - θ) y = 0 := h (by
    intro f hfs hfc hfu
    let fℂ : Test := ⟨fun y => (f y : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hfs,
      hfc.comp_left Complex.ofReal_zero⟩
    have hfℂ : tsupport (fℂ : G → ℂ) ⊆ U :=
      (tsupport_comp_subset Complex.ofReal_zero f).trans hfu
    have h₁ := hη.2 fℂ hfℂ
    have h₂ := hθ.2 fℂ hfℂ
    change (∫ y, (fℂ : G → ℂ) y * (η y - θ y) ∂μ) = 0
    simp only [mul_sub]
    rw [integral_sub h₁.1 h₂.1, ← h₁.2, ← h₂.2, sub_self])
  exact hz.mono fun y hy hyU => sub_eq_zero.mp (hy hyU)

set_option maxHeartbeats 950000 in
/-- Local representatives on a cover agree almost everywhere with the
smooth representative on a conull open set and give its global pairing. -/
theorem IsSmoothHaarRepresentativeOn.extend_of_local [IsManifold I ∞ G] [IsLocallyFiniteMeasure μ]
    {D : Test →ₗ[ℂ] ℂ} {R : Set G} (hR : IsOpen R) (hRae : ∀ᵐ x ∂μ, x ∈ R)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D R θ)
    (hlocal : ∀ x : G, ∃ U : Opens G, x ∈ U ∧ ∃ η : G → ℂ, IsLocalHaarRepresentativeOn I μ D U η) :
    LocallyIntegrable θ μ ∧ ∀ f : Test, D f = ∫ y, (f : G → ℂ) y * θ y ∂μ := by
  have hθR : IsLocalHaarRepresentativeOn I μ D R θ :=
    ⟨hθ.1.continuousOn.locallyIntegrableOn hR.measurableSet, hθ.2.2⟩
  have hloc (x : G) : ∃ U : Opens G, x ∈ U ∧ IsLocalHaarRepresentativeOn I μ D U θ := by
    obtain ⟨U, hx, η, hη⟩ := hlocal x
    have h := ae_eq_of_localHaarRepresentatives I μ (U.isOpen.inter hR)
      (hη.mono I μ inter_subset_left) (hθR.mono I μ inter_subset_right)
    have hae : η =ᵐ[μ.restrict (U : Set G)] θ := by
      apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
      filter_upwards [h, hRae] with y hy hyR hyU
      exact hy ⟨hyU, hyR⟩
    exact ⟨U, hx, hη.congr I μ U.isOpen.measurableSet hae⟩
  have hθint : LocallyIntegrable θ μ := by
    intro x
    obtain ⟨U, hx, h⟩ := hloc x
    have hi := h.1 x hx
    rwa [U.isOpen.nhdsWithin_eq hx] at hi
  have hi (f : Test) : Integrable (fun y => (f : G → ℂ) y * θ y) μ :=
    hθint.integrable_smul_left_of_hasCompactSupport f.contMDiff.continuous f.hasCompactSupport
  let T : Test →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, (f : G → ℂ) y * θ y ∂μ
      map_add' := fun f g => by
        change (∫ y, ((f : G → ℂ) y + (g : G → ℂ) y) * θ y ∂μ) = _
        simp only [add_mul]
        exact integral_add (hi f) (hi g)
      map_smul' := fun c f => by
        change (∫ y, (c * (f : G → ℂ) y) * θ y ∂μ) = c * ∫ y, (f : G → ℂ) y * θ y ∂μ
        simp only [mul_assoc, integral_const_mul] }
  have hzero : ManifoldDistributionIsLocallyVanishingOn I (D - T) univ := by
    intro x _
    obtain ⟨U, hx, h⟩ := hloc x
    exact ⟨U, hx, fun f hf => sub_eq_zero.mpr (h.2 f hf).2⟩
  exact ⟨hθint, fun f => sub_eq_zero.mp (hzero.isVanishingOn I f (subset_univ _))⟩

variable [Group G] [LieGroup I ∞ G] [I.Boundaryless] [μ.IsHaarMeasure]

set_option maxHeartbeats 1250000 in
/-- A Haar representative of an invariant distribution transports through
conjugation to the inverse image of its domain. -/
theorem IsLocalHaarRepresentativeOn.conjugation
    (hclass : IsHarishChandraClass (G := G) I) {D : Test →ₗ[ℂ] ℂ}
    (hD : IsConjugationInvariantDistribution I D) (k : G)
    {U : Opens G} {η : G → ℂ} (hη : IsLocalHaarRepresentativeOn I μ D U η) :
    IsLocalHaarRepresentativeOn I μ D ((fun y : G => k * y * k⁻¹) ⁻¹' (U : Set G))
      (fun y => η (k * y * k⁻¹)) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let e : G ≃ₜ G := (Homeomorph.mulLeft k).trans (Homeomorph.mulRight k⁻¹)
  have he : MeasurePreserving e μ μ :=
    ⟨e.continuous.measurable, map_conjugation_eq_of_harishChandraClass I hclass μ k⟩
  have he' : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  let V : Set G := e ⁻¹' (U : Set G)
  have hV : IsOpen V := U.isOpen.preimage e.continuous
  change IsLocalHaarRepresentativeOn I μ D V (η ∘ e)
  refine ⟨?_, fun f hf => ?_⟩
  · intro y hy
    have hy' : e y ∈ U := hy
    obtain ⟨W, hW, hWi⟩ := hη.1 (e y) hy'
    have hW' : W ∈ 𝓝 (e y) := (U.isOpen.nhdsWithin_eq hy') ▸ hW
    refine ⟨e ⁻¹' W, (hV.nhdsWithin_eq hy).symm ▸ e.continuous.continuousAt hW', ?_⟩
    exact (he.integrableOn_comp_preimage he').mpr hWi
  · let F := conjugateManifoldTest I k⁻¹ f
    let c (y : G) := k⁻¹ * y * (k⁻¹)⁻¹
    have hc : Continuous c := (contMDiff_conjugation I k⁻¹).continuous
    have hinv (y : G) : e (c y) = y := by
      change k * (k⁻¹ * y * (k⁻¹)⁻¹) * k⁻¹ = y
      simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    have hs : tsupport (F : G → ℂ) ⊆ c ⁻¹' tsupport (f : G → ℂ) :=
      closure_minimal (fun y hy => subset_tsupport (f : G → ℂ) hy)
        ((isClosed_tsupport (f := (f : G → ℂ))).preimage hc)
    have hFU : tsupport (F : G → ℂ) ⊆ U := by
      intro y hy
      have h := hf (hs hy)
      change e (c y) ∈ (U : Set G) at h
      rwa [hinv] at h
    obtain ⟨hFi, hF⟩ := hη.2 F hFU
    have hcomp (y : G) : (F : G → ℂ) (e y) * η (e y) = (f : G → ℂ) y * η (e y) := by
      change (f : G → ℂ) (c (e y)) * η (e y) = _
      rw [show c (e y) = y from e.injective (hinv (e y))]
    have hEq : (fun y => (F : G → ℂ) (e y) * η (e y)) = fun y => (f : G → ℂ) y * η (e y) :=
      funext hcomp
    have hFi' := (he.integrable_comp_emb he').mpr hFi
    change Integrable (fun y => (F : G → ℂ) (e y) * η (e y)) μ at hFi'
    have hI := he.integral_comp he' (fun y => (F : G → ℂ) y * η y)
    rw [hEq] at hFi' hI
    exact ⟨hFi', (hD.2 k⁻¹ f).symm.trans (hF.trans hI.symm)⟩

local notation "Split(" a ")" => IsCompl (LinearMap.range (conjugationDifference I a))
  (LinearMap.ker (conjugationDifference I a))

set_option maxHeartbeats 1400000 in
/-- Local Haar representation at split points suffices for the character
representation, by conjugacy contraction and the conull regular locus. -/
theorem IrreducibleUnitaryHilbertRepresentation.exists_regularCharacterFunction_of_splitLocalHaar
    (hclass : IsHarishChandraClass (G := G) I) {K : Subgroup G}
    (π : IrreducibleUnitaryHilbertRepresentation G K)
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f))
    (hlocal : ∀ a : G, Split(a) →
      ∃ U : Opens G, a ∈ U ∧ ∃ η : G → ℂ,
        IsLocalHaarRepresentativeOn I μ (π.characterTraceLinear I μ hTrace) U η) :
    ∃ θ : G → ℂ, π.IsRegularCharacterFunction I μ θ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let D := π.characterTraceLinear I μ hTrace
  have hD : IsConjugationInvariantDistribution I D :=
    (π.isHarishChandraInvariantEigendistribution_characterTraceLinear I μ hclass hTrace).1
  obtain ⟨θ, hθ, hcenter⟩ := π.exists_regularTraceRepresentative I μ hclass hTrace
  have hloc (g : G) : ∃ U : Opens G, g ∈ U ∧ ∃ η : G → ℂ,
      IsLocalHaarRepresentativeOn I μ D U η := by
    obtain ⟨a, ha, hlim⟩ := hasSplitAdjointConjugacyLimit I hclass g
    obtain ⟨U, hU, η, hη⟩ := hlocal a ha
    obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.mp hlim U U.isOpen hU
    let V : Opens G := ⟨(fun y : G => k * y * k⁻¹) ⁻¹' (U : Set G),
      U.isOpen.preimage (contMDiff_conjugation I k).continuous⟩
    exact ⟨V, hk, _, hη.conjugation I μ hclass hD k⟩
  have hRae : ∀ᵐ x ∂μ, IsHarishChandraRegular I x :=
    ae_iff.mpr (measure_zero_not_isHarishChandraRegular_of_harishChandraClass I hclass μ)
  obtain ⟨hθint, hrep⟩ := hθ.extend_of_local I μ (isOpen_setOf_isHarishChandraRegular I) hRae hloc
  refine ⟨θ, hθ.1.continuousOn, hcenter, fun f => ?_⟩
  exact ⟨hθint.integrable_smul_left_of_hasCompactSupport f.contMDiff.continuous f.hasCompactSupport,
    hTrace f, hrep f⟩

end Langlands.Archimedean
