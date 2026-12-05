import Langlands.Shimura.PEL.HarrisNonEllipticCompactness
import Langlands.Analysis.Local.QuotientHaarInStages
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vanishing of non-elliptic stable orbital integrals for the Harris group -/

noncomputable section

open Algebra NumberField Filter Topology MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

private theorem isCompact_univ_leftQuotient_subgroupOf
    {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {T H : Subgroup L} (hTH : T ≤ H) (hH : IsClosed (H : Set L)) {K : Set L} (hK : IsCompact K)
    (hcover : ∀ h ∈ H, ∃ t ∈ T, ∃ k ∈ K, t * k = h) :
    IsCompact (Set.univ : Set (LeftQuotient (T.subgroupOf H))) := by
  let q := leftQuotientMap (T.subgroupOf H)
  let S : Set H := Subtype.val ⁻¹' K
  have hS : IsCompact S := hH.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have himage : q '' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨h, rfl⟩ := (leftQuotient_isOpenQuotientMap (T.subgroupOf H)).surjective p
    obtain ⟨t, ht, k, hk, he⟩ := hcover h.val h.property
    let kH : H := ⟨k, by
      rw [← inv_mul_cancel_left t k, he]
      exact H.mul_mem (H.inv_mem (hTH ht)) h.property⟩
    refine ⟨kH, hk, (leftQuotient_mk_eq_mk_iff (T.subgroupOf H) kH h).mpr ?_⟩
    change h.val * k⁻¹ ∈ T
    rw [← he, mul_inv_cancel_right]
    exact ht
  rw [← himage]
  exact hS.image (leftQuotient_isOpenQuotientMap (T.subgroupOf H)).continuous

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

section OrbitalIntegrals

variable [Module.Finite ℚ A]

private theorem weightedIntegral_eq_mul_orbitalIntegral {δ₀ δ : G} {μ : Measure G₁}
    {c₀ c : ℝ} (O₀ : OrbitalMeasures D C μ δ₀ c₀) (O : OrbitalMeasures D C μ δ c)
    (hTH : sliceCentralizer D δ₀ ≤ sliceCentralizer D δ)
    (hcomp : IsCompact (Set.univ : Set (LeftQuotient
      ((sliceCentralizer D δ₀).subgroupOf (sliceCentralizer D δ)))))
    {ρ : G₁ → ℝ≥0}
    (hρ : IsNormalizingFunction (sliceCentralizer D δ₀) O₀.centralizer (fun g => (ρ g : ℝ≥0∞)))
    (φ : G₁ → ℂ) (hφ : Continuous φ) [IsHaarMeasure μ] :
    ∃ b : ℂ, b ≠ 0 ∧
      (∫ g, (ρ g : ℝ) • φ (g⁻¹ * normalized σ δ * g) ∂μ) =
        b * orbitalIntegral (normalized σ δ) O.quotient φ := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let T := sliceCentralizer D δ₀
  let H := sliceCentralizer D δ
  let R := T.subgroupOf H
  have hT : IsClosed (T : Set G₁) := isClosed_sliceCentralizer D δ₀
  have hH : IsClosed (H : Set G₁) := isClosed_sliceCentralizer D δ
  have hR : IsClosed (R : Set H) := hT.preimage continuous_subtype_val
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G₁)
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient R) := borel _
  let : BorelSpace (LeftQuotient R) := ⟨rfl⟩
  let := O₀.haar
  let := O₀.rightInvariant
  let := O.haar
  let := O.rightInvariant
  let : O.centralizer.Regular := regular_of_haar_secondCountable O.centralizer
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hTH
  let η := O₀.centralizer.map e.symm
  let : LocallyCompactSpace R := hR.locallyCompactSpace
  let : SecondCountableTopology R :=
    TopologicalSpace.Subtype.secondCountableTopology (R : Set H)
  let : IsHaarMeasure η := e.symm.isHaarMeasure_map O₀.centralizer
  let : IsMulRightInvariant η := isMulRightInvariant_map e.symm O₀.centralizer
  let : η.Regular := regular_of_haar_secondCountable η
  have hη : η.map e = O₀.centralizer := e.toHomeomorph.toMeasurableEquiv.map_map_symm
  obtain ⟨ν, hν⟩ := compatibleMeasureExists R hR O.centralizer η
  let : ν.Regular := hν.regular
  have hfin : ν Set.univ ≠ ⊤ := hcomp.measure_lt_top.ne
  have hpos : ν Set.univ ≠ 0 := measure_univ_ne_zero.mpr hν.nonzero
  let f : G₁ → ℂ := fun g => φ (g⁻¹ * normalized σ δ * g)
  have hfm : Measurable f :=
    (hφ.comp ((continuous_inv.mul continuous_const).mul continuous_id)).measurable
  have hleft (h : H) (g : G₁) : f (h.val * g) = f g :=
    congrArg φ (twistedConj_left_mul (MonoidHom.id G₁) (normalized σ δ) h g)
  have hdesc : descend H f hleft =
      twistedOrbitFunction (MonoidHom.id G₁) (normalized σ δ) φ := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  have h := O₀.compatible.integral_descend_stages_of_haar hT hH hTH
    hη O.compatible hν hfin f hfm hleft
  refine ⟨(ν Set.univ).toReal, Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_ne_zero.mpr ⟨hpos, hfin⟩), ?_⟩
  have he := O₀.compatible.integral_descend_eq hT hρ f hfm
    (descend_invariant_of_le hTH hleft)
  simpa only [ENNReal.coe_toReal, f, hdesc, orbitalIntegral, twistedOrbitalIntegral]
    using he.symm.trans h

private theorem orbitalIntegral_eq_zero_of_isSemisimple {χ : Subgroup.center G →* ℂˣ}
    {μ : Measure G₁} [IsHaarMeasure μ] (f : TestFunction σ χ)
    (hf : HasRegularNonEllipticVanishing D C μ f.toFun) {γ : G}
    (hγ : IsSemisimple D C γ) (he : ¬ IsElliptic D C γ)
    {c : ℝ} (O : OrbitalMeasures D C μ γ c) :
    orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun) = 0 := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  obtain ⟨F₀⟩ := nonempty_nonEllipticFrame D C hγ he
  obtain ⟨s₀, hs₀⟩ := F₀.eventually_injective_rotatedEigenvalue.exists
  let δ₀ := F₀.deformed s₀
  let T := sliceCentralizer D δ₀
  have hT : IsClosed (T : Set G₁) := isClosed_sliceCentralizer D δ₀
  have hreg₀ := F₀.isRegularSemisimple_deformed s₀ hs₀
  obtain ⟨O₀⟩ := nonempty_normalized_orbitalMeasures D C μ δ₀ (hreg₀.isSemisimple D C)
  let := O₀.haar
  let := O₀.rightInvariant
  obtain ⟨ρ, hρc, hρ, hcut⟩ := exists_continuous_isNormalizingFunction T hT O₀.centralizer
  let φ := orbitalTest D γ f.toFun
  have hφ : Continuous φ :=
    (continuous_of_isSmoothReal σ f.smooth).comp (continuous_const.mul continuous_subtype_val)
  have hL : IsCompact (tsupport φ) := by
    change HasCompactSupport (orbitalTest D γ f.toFun)
    rw [orbitalTest_eq_scale_smul D f γ]
    exact f.compact.mono (Function.support_const_smul_subset _ _)
  obtain ⟨K, hK, hnear⟩ := F₀.exists_compact_mul_cover_conjugators s₀ hL
  obtain ⟨K', hK', hcut'⟩ := hcut K hK
  let integrand (s : ℝ) (g : G₁) := (ρ g : ℝ) • φ (g⁻¹ * normalized σ (F₀.deformed s) * g)
  let J (s : ℝ) := ∫ g, integrand s g ∂μ
  obtain ⟨R, hR⟩ := hK'.bddAbove_image (NNReal.continuous_coe.comp hρc).continuousOn
  obtain ⟨B, hB⟩ := hL.bddAbove_image hφ.norm.continuousOn
  let bound := K'.indicator (fun (_ : G₁) => max R 0 * max B 0)
  have hbound : Integrable bound μ :=
    (integrableOn_const hK'.measure_lt_top.ne).integrable_indicator hK'.measurableSet
  have hnorm : Continuous (fun s : ℝ => normalized σ (F₀.deformed s)) := by
    simp only [F₀.normalized_deformed]
    exact continuous_const.mul F₀.continuous_rotation
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g, ‖integrand s g‖ ≤ bound g := by
    filter_upwards [hnear] with s hs g
    by_cases hz : integrand s g = 0
    · rw [hz, _root_.norm_zero]
      exact Set.indicator_nonneg (fun _ _ =>
        mul_nonneg (le_max_right R 0) (le_max_right B 0)) _
    · let x := g⁻¹ * normalized σ (F₀.deformed s) * g
      have hρg : ρ g ≠ 0 := fun h => hz (by simp [integrand, h])
      have hφx : φ x ≠ 0 := fun h => hz (by
        change (ρ g : ℝ) • φ x = 0
        rw [h, smul_zero])
      have hx : x ∈ tsupport φ := subset_tsupport _ hφx
      obtain ⟨t, ht, k, hk, e⟩ := hs g hx
      have hg : g ∈ K' := e ▸ hcut' ⟨t, ht⟩ k hk (fun h => hρg (e ▸ h))
      change ‖(ρ g : ℝ) • φ x‖ ≤ K'.indicator (fun _ => max R 0 * max B 0) g
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
        Set.indicator_of_mem hg]
      exact mul_le_mul ((hR ⟨g, hg, rfl⟩).trans (le_max_left _ _))
        ((hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hlim : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 (J 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall fun s =>
        ((NNReal.continuous_coe.comp hρc).smul
          (hφ.comp ((continuous_inv.mul continuous_const).mul continuous_id))).aestronglyMeasurable
    · exact (hdom.filter_mono nhdsWithin_le_nhds).mono fun _ hs => ae_of_all _ hs
    · exact hbound
    · refine ae_of_all _ fun g => ?_
      have hc : Continuous (fun s : ℝ => g⁻¹ * normalized σ (F₀.deformed s) * g) :=
        ((continuous_const (y := g⁻¹)).mul hnorm).mul (continuous_const (y := g))
      have h : Continuous (fun s => integrand s g) :=
        (continuous_const (y := (ρ g : ℝ))).smul (hφ.comp hc)
      exact h.continuousAt.continuousWithinAt
  have hJ : ∀ᶠ s in 𝓝[>] (0 : ℝ), J s = 0 := by
    filter_upwards [F₀.eventually_injective_rotatedEigenvalue] with s hs
    let δ := F₀.deformed s
    have hreg := F₀.isRegularSemisimple_deformed s hs
    obtain ⟨O'⟩ := nonempty_normalized_orbitalMeasures D C μ δ (hreg.isSemisimple D C)
    have hTH : T = sliceCentralizer D δ := F₀.sliceCentralizer_deformed_eq s₀ s hs₀ hs
    have hcomp : IsCompact (Set.univ : Set (LeftQuotient
        (T.subgroupOf (sliceCentralizer D δ)))) := by
      apply isCompact_univ_leftQuotient_subgroupOf hTH.le (isClosed_sliceCentralizer D δ)
        (isCompact_singleton (x := (1 : G₁)))
      intro g hg
      exact ⟨g, hTH ▸ hg, 1, Set.mem_singleton _, mul_one _⟩
    obtain ⟨b, _, hb⟩ := weightedIntegral_eq_mul_orbitalIntegral D C O₀ O' hTH.le hcomp hρ φ hφ
    have hzero := orbitalIntegral_eq_zero_of_isRegularSemisimple D C hf
      hreg (F₀.not_isElliptic_deformed s) zero_lt_one O'
    rw [F₀.orbitalTest_deformed] at hzero
    change J s = _
    rw [show J s = _ from hb, show orbitalIntegral (normalized σ δ) O'.quotient φ = 0 from hzero,
      mul_zero]
  have hJ₀ : J 0 = 0 := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds hJ
  have hTH : T ≤ sliceCentralizer D γ := F₀.sliceCentralizer_deformed_le s₀ hs₀
  obtain ⟨K₀, hK₀, hcover⟩ := F₀.exists_compact_mul_cover_splitCentralizer s₀
  have hcomp : IsCompact (Set.univ : Set (LeftQuotient
      (T.subgroupOf (sliceCentralizer D γ)))) := by
    apply isCompact_univ_leftQuotient_subgroupOf hTH (isClosed_sliceCentralizer D γ) hK₀
    intro g hg
    exact hcover g (F₀.sliceCentralizer_le_splitPoint _ hg)
  obtain ⟨b, hb, hJγ⟩ := weightedIntegral_eq_mul_orbitalIntegral D C O₀ O hTH hcomp hρ φ hφ
  have hγ₀ : normalized σ (F₀.deformed 0) = normalized σ γ := by
    rw [F₀.normalized_deformed, F₀.rotation_zero, mul_one]
  have hJ' : J 0 = b * orbitalIntegral (normalized σ γ) O.quotient φ := by
    simpa only [J, integrand, hγ₀] using hJγ
  rw [hJ₀, eq_comm] at hJ'
  exact (mul_eq_zero.mp hJ').resolve_left hb

end OrbitalIntegrals

/-- Stable orbital integrals vanishing at every regular non-elliptic Harris point
vanish at every non-elliptic semisimple Harris point. -/
theorem harrisStableOrbitalNonEllipticVanishing :
    HarrisStableOrbitalNonEllipticVanishingStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hf γ _ he M
  let := hμ
  unfold stableOrbitalIntegral
  apply Finset.sum_eq_zero
  intro i _
  have hei : ¬ IsElliptic D C (M.representatives i) :=
    he ∘ (isElliptic_iff_of_isStablyConjugate D C (M.inStableClass i)).mpr
  rw [orbitalIntegral_eq_zero_of_isSemisimple D C f hf (M.semisimple i) hei (M.orbital i),
    mul_zero]

end Langlands.Shimura.KottwitzReal
