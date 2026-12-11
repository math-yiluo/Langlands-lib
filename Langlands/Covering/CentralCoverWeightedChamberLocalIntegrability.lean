import Langlands.Covering.CentralCoverWeightedHilbertRealization
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.LeftCosetLocalMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Local integrability on a covering Siegel chamber -/

noncomputable section
set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints LeftCosetSpace WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "μE" => coverHaarMeasure hπ
local notation "ΓP" => parabolicPrincipalSubgroup F p
local notation "Γ" => MonoidHom.range (parabolicRationalLift σ p)
local notation "D" => fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p)
local notation "X" => LeftCosetSpace σ.range
local notation "qE" => LeftCosetSpace.mk σ.range

include hπ in
/-- The proper covering of the adelic group is second countable. -/
theorem IsFiniteCentralCovering.secondCountableTopology :
    SecondCountableTopology E := by
  let : SigmaCompactSpace E :=
    ⟨⟨fun n => π ⁻¹' compactCovering A n,
      fun n => hπ.isProperMap.isCompact_preimage (isCompact_compactCovering A n),
      by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  choose e he _ using hπ.isCoveringMap.isLocalHomeomorph
  obtain ⟨I, hI, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, he x⟩)
  let : Countable I := hI.to_subtype
  let : ∀ i : I, SecondCountableTopology (e i.val).source :=
    fun i => (e i.val).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : I => (e i.val).source) (fun i => (e i.val).open_source) ?_
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨hiI, hx⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hx⟩

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
    [IsClosedImmersion p.hom.hom.left] [IsTopologicalGroup E] [TopologicalSpace E] in
private theorem parabolicRationalLift_le :
    Γ ≤ σ.range := by
  rintro _ ⟨q, rfl⟩
  exact ⟨Subgroup.inclusion (parabolicPrincipalSubgroup_le F p) q, rfl⟩

omit [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] [TopologicalSpace E] in
include hσ in
private theorem height_lifted_parabolic_mul (g : Γ) (x : E) :
    hK.height (π (g.val * x)) = hK.height (π x) := by
  obtain ⟨q, hq⟩ := g.property
  rw [← hq, map_mul]
  change hK.height (π (σ (Subgroup.inclusion (parabolicPrincipalSubgroup_le F p) q)) * π x) =
    hK.height (π x)
  rw [hσ]
  change hK.height ((q : A) * π x) = hK.height (π x)
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := q.property
  rw [← hz]
  exact hK.height_rational_mul z (π x)

omit [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
include hπ in
private theorem measurable_coverChamberDensity (ell : RealCharacterDual F P → ℝ)
    (hell : Continuous ell) (S : Set (RealCharacterDual F P))
    (hS : @MeasurableSet _ (borel _) S) :
    Measurable (chamberDensity F p hK ell S ∘ π) := by
  let : MeasurableSpace (RealCharacterDual F P) := borel _
  let : BorelSpace (RealCharacterDual F P) := ⟨rfl⟩
  have hw : Measurable (chamberDensity F p hK ell S) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.mul
      (hell.comp hK.continuous_height)).rexp)).measurable.indicator
      (hK.continuous_height.measurable hS)
  exact hw.comp hπ.isCoveringMap.continuous.measurable

/-- If rational translates reach the open height region, a measurable
representative of finite weighted square integral pulls back to a locally
integrable function for the Haar measure used in covering convolution. -/
def CoverWeightedChamberLocalIntegrabilityStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  ∀ (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (S : Set (RealCharacterDual F P)), IsOpen S →
  (∀ a : A, ∃ r : rationalSubgroup F G, hK.height (r.val * a) ∈ S) →
  ∀ (f : X → ℂ), Measurable f →
  coverChamberSquareIntegral hK hπ ell S (f ∘ qE) < ∞ →
  LocallyIntegrable (f ∘ qE) μE

include hσ in
theorem coverWeightedChamberLocalIntegrability :
    CoverWeightedChamberLocalIntegrabilityStatement hK hπ (σ := σ) := by
  intro ell hell S hS hcover f hf hfin
  let : T2Space E := hπ.t2Space
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  let : SecondCountableTopology E := hπ.secondCountableTopology
  let : (coverHaarMeasure hπ).IsHaarMeasure := isHaarMeasure_coverHaarMeasure hπ
  let Γ₀ := Γ
  have hRd : IsDiscrete (σ.range : Set E) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr (rationalLift_discreteTopology hπ hσ)
  have hΓ : IsDiscrete (Γ₀ : Set E) := hRd.mono parabolicRationalLift_le
  let H := hK.height ∘ π
  have hH : Continuous H := hK.continuous_height.comp hπ.isCoveringMap.continuous
  let w := chamberDensity F p hK ell S ∘ π
  have hw : Measurable w := measurable_coverChamberDensity hK hπ ell hell S hS.measurableSet
  let fE := f ∘ qE
  have hfE : Measurable fE := hf.comp (measurable_mk _)
  have hsq : Measurable (fun x => ‖fE x‖ₑ ^ (2 : ℕ)) := hfE.enorm.pow_const _
  let k := fun x => w x * ‖fE x‖ₑ ^ (2 : ℕ)
  let kQ : LeftCosetSpace Γ₀ → ℝ≥0∞ := LeftCosetSpace.lift Γ₀ k fun g x => by
    have hfx : fE (g.val * x) = fE x :=
      congrArg f (mk_subgroup_mul σ.range ⟨g, parabolicRationalLift_le g.property⟩ x)
    have hwx : w (g.val * x) = w x :=
      congrArg (S.indicator fun a => ENNReal.ofReal (Real.exp (-2 * ell a)))
        (height_lifted_parabolic_mul hK hσ g x)
    change w (g.val * x) * ‖fE (g.val * x)‖ₑ ^ (2 : ℕ) = w x * ‖fE x‖ₑ ^ (2 : ℕ)
    rw [hwx, hfx]
  have hkQ : Measurable kQ := measurable_from_quotient.mpr (hw.mul hsq)
  have hQ : (∫⁻ z, kQ z ∂discreteQuotientMeasure Γ₀ hΓ μE) < ∞ := by
    rw [discreteQuotientMeasure_eq Γ₀ hΓ μE (isFundamentalDomain_preimage_parabolic hπ hσ),
      quotientMeasure, lintegral_map hkQ (measurable_mk Γ₀)]
    rw [coverChamberSquareIntegral, coverFrameMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hw hsq] at hfin
    exact hfin
  have hloc := (isQuotientCoveringMap_mk Γ₀ hΓ).isCoveringMap.isLocalHomeomorph.isLocallyInjective
  intro x
  obtain ⟨r, hr⟩ := hcover (π x)
  let e := Homeomorph.mulLeft (σ r)
  let y := e x
  have hy : H y ∈ S := by
    change hK.height (π (σ r * x)) ∈ S
    rwa [map_mul, hσ]
  obtain ⟨U, hUo, hyU, hUi⟩ := hloc y
  have hV : U ∩ H ⁻¹' S ∈ 𝓝 y :=
    inter_mem (hUo.mem_nhds hyU) ((hS.preimage hH).mem_nhds hy)
  obtain ⟨C, ⟨hCn, hCc⟩, hCs⟩ := (compact_basis_nhds y).mem_iff.mp hV
  have hCm := hCc.isClosed.measurableSet
  let ν := (μE).restrict C
  have hCint : (∫⁻ g, k g ∂ν) < ∞ := by
    have h := lintegral_restrict_le_discreteQuotientMeasure Γ₀ hΓ μE C hCm
      (hUi.mono fun _ hz => (hCs hz).1) univ MeasurableSet.univ
      (fun _ _ => mem_univ _) kQ hkQ
    rw [Measure.restrict_univ] at h
    exact h.trans_lt hQ
  obtain ⟨M, hM⟩ := hCc.bddAbove_image (hell.comp hH).continuousOn
  let b := ENNReal.ofReal (Real.exp (-2 * M))
  have hb : 0 < b := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hbd (g : E) (hg : g ∈ C) : b ≤ w g := by
    change b ≤ chamberDensity F p hK ell S (π g)
    rw [chamberDensity, indicator_of_mem (show π g ∈ hK.height ⁻¹' S from (hCs hg).2)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hM ⟨g, hg, rfl⟩) (by norm_num)))
  have hprod : b * (∫⁻ g, ‖fE g‖ₑ ^ (2 : ℕ) ∂ν) < ∞ := by
    rw [← lintegral_const_mul b hsq]
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hCint
    filter_upwards [ae_restrict_mem hCm] with g hg
    exact mul_le_mul_left (hbd g hg) _
  have hf2 : MemLp fE 2 ν := by
    have hfinite : (∫⁻ g, ‖fE g‖ₑ ^ (2 : ℕ) ∂ν) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.mul_top hb.ne'] at hprod
      exact lt_irrefl _ hprod
    rw [memLp_iff]
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
      hfE.aestronglyMeasurable, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfinite
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hCc.measure_lt_top⟩
  have hiC : IntegrableOn fE C μE := hf2.integrable (by norm_num)
  refine ⟨e ⁻¹' C, e.continuous.continuousAt.preimage_mem_nhds hCn, ?_⟩
  have hm : Measure.map e μE = μE := map_mul_left_eq_self μE (σ r)
  have he : fE ∘ e = fE := funext fun g =>
    congrArg f (mk_subgroup_mul σ.range ⟨σ r, r, rfl⟩ g)
  change IntegrableOn fE (e ⁻¹' C) μE
  rw [← he]
  apply (integrableOn_map_equiv e.toMeasurableEquiv).mp
  change IntegrableOn fE C (Measure.map e μE)
  rwa [hm]

include hσ in
/-- A weighted automorphic null set has Haar-null preimage when every
rational orbit meets the height region. -/
theorem coverHaar_preimage_eq_zero (ell : RealCharacterDual F P → ℝ) (hell : Continuous ell)
    (S : Set (RealCharacterDual F P)) (hS : @MeasurableSet _ (borel _) S)
    (hcover : ∀ a : A, ∃ r : rationalSubgroup F G, hK.height (r.val * a) ∈ S)
    {N : Set X} (hN : MeasurableSet N)
    (h0 : coverAutomorphicMeasure hK hπ σ ell S N = 0) : μE (qE ⁻¹' N) = 0 := by
  let : MeasurableSpace (RealCharacterDual F P) := borel _
  let : BorelSpace (RealCharacterDual F P) := ⟨rfl⟩
  let : SecondCountableTopology E := hπ.secondCountableTopology
  let : Countable σ.range := countable_of_isDiscrete σ.range
    (SetLike.isDiscrete_iff_discreteTopology.mpr (rationalLift_discreteTopology hπ hσ))
  let : (coverHaarMeasure hπ).IsHaarMeasure := isHaarMeasure_coverHaarMeasure hπ
  let H := hK.height ∘ π
  let w := chamberDensity F p hK ell S ∘ π
  let Z := qE ⁻¹' N ∩ H ⁻¹' S
  have hpre : MeasurableSet (qE ⁻¹' N) := measurable_mk _ hN
  have hZm : MeasurableSet Z :=
    hpre.inter ((hK.continuous_height.comp hπ.isCoveringMap.continuous).measurable hS)
  have hw := measurable_coverChamberDensity hK hπ ell hell S hS
  change Measure.map qE (((μE).restrict (π ⁻¹' D)).withDensity w) N = 0 at h0
  rw [Measure.map_apply (measurable_mk _) hN, withDensity_apply _ hpre] at h0
  have hz : ((μE).restrict (π ⁻¹' D)) Z = 0 := by
    have hae := (lintegral_eq_zero_iff hw).mp h0
    have hsub : Z ⊆ {g | ¬ w g = (0 : E → ℝ≥0∞) g} := by
      rintro x ⟨_, hx⟩
      change chamberDensity F p hK ell S (π x) ≠ 0
      rw [chamberDensity, indicator_of_mem (show π x ∈ hK.height ⁻¹' S from hx)]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hnull := measure_mono_null hsub (ae_iff.mp hae)
    change (((μE).restrict (π ⁻¹' D)).restrict (qE ⁻¹' N)) Z = 0 at hnull
    rwa [Measure.restrict_apply hZm, inter_eq_left.mpr inter_subset_left] at hnull
  have hZD : μE (Z ∩ π ⁻¹' D) = 0 := by
    rwa [Measure.restrict_apply hZm] at hz
  have hcov : qE ⁻¹' N ⊆ ⋃ c : σ.range, (fun x : E => c.val * x) ⁻¹' (Z ∩ π ⁻¹' D) := by
    intro x hx
    obtain ⟨r, hr⟩ := hcover (π x)
    obtain ⟨g, hg, _⟩ := existsUnique_mul_mem_preimage (s := parabolicRationalLift σ p)
      (fun q => hσ ((Subgroup.inclusion (parabolicPrincipalSubgroup_le F p)) q))
      (fundamentalDomain_unique ΓP (isDiscrete_parabolicPrincipalSubgroup F p)) (σ r * x)
    let c : σ.range :=
      ⟨g.val * σ r, σ.range.mul_mem (parabolicRationalLift_le g.property) ⟨r, rfl⟩⟩
    refine mem_iUnion.mpr ⟨c, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change qE (c.val * x) ∈ N
      rwa [mk_subgroup_mul]
    · change hK.height (π ((g.val * σ r) * x)) ∈ S
      rwa [mul_assoc, height_lifted_parabolic_mul hK hσ, map_mul, hσ]
    · change (g.val * σ r) * x ∈ π ⁻¹' D
      rwa [mul_assoc]
  exact measure_mono_null hcov (measure_iUnion_null fun c => by
    rw [measure_preimage_mul]
    exact hZD)

include hσ in
/-- Measurable representatives of the same weighted class pull back to
functions agreeing almost everywhere for covering Haar measure. -/
theorem coverHaar_ae_eq_of_automorphic_ae_eq
    (ell : RealCharacterDual F P → ℝ) (hell : Continuous ell)
    (S : Set (RealCharacterDual F P)) (hS : @MeasurableSet _ (borel _) S)
    (hcover : ∀ a : A, ∃ r : rationalSubgroup F G, hK.height (r.val * a) ∈ S)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (heq : f =ᵐ[coverAutomorphicMeasure hK hπ σ ell S] g) :
    f ∘ qE =ᵐ[μE] g ∘ qE :=
  ae_iff.mpr (coverHaar_preimage_eq_zero hK hπ hσ ell hell S hS hcover
    (measurableSet_eq_fun hf hg).compl (ae_iff.mp heq))

end Langlands.Covering.CentralCover
