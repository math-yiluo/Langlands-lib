import Langlands.Stabilization.Geometric.ConjugacyMeasure
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Comparison of orbital measures by Radon–Nikodym derivatives -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.TraceFormula Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem invariant_density (x : G) (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν]
    (hν : ν ≠ 0) (hx : ∀ᵐ y ∂ν, IsConj x y) (hi : ConjugacyInvariant μ)
    (hj : ConjugacyInvariant ν) (hle : μ ≤ ν) : ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  let f := μ.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hs : ∀ᵐ y ∂ν, ∀ᵐ g ∂(Measure.haar : Measure G), f (g⁻¹ * y * g) = f y := by
    refine (Measure.ae_ae_comm (p := fun g y : G => f (g⁻¹ * y * g) = f y) ?_).mp ?_
    · exact measurableSet_eq_fun
        (hf.comp ((measurable_fst.inv.mul measurable_snd).mul measurable_fst))
        (hf.comp measurable_snd)
    · filter_upwards with g
      let e := (MeasurableEquiv.mulLeft g⁻¹).trans (MeasurableEquiv.mulRight g)
      have h := e.measurableEmbedding.rnDeriv_map μ ν
      have he : μ.map e = μ := hi g
      have he' : ν.map e = ν := hj g
      rw [he, he'] at h
      exact h
  have : (ae ν).NeBot := ae_neBot.mpr hν
  obtain ⟨y, hy, hy', hfin⟩ := (hx.and (hs.and (μ.rnDeriv_lt_top ν))).exists
  have hc : f =ᵐ[ν] fun _ => f y := by
    filter_upwards [hx, hs] with z hz hz'
    obtain ⟨k, rfl⟩ := isConj_iff.mp (hy.symm.trans hz)
    have ht := (measurePreserving_mul_left (Measure.haar : Measure G) k⁻¹).quasiMeasurePreserving.ae hy'
    obtain ⟨g, hg, hg'⟩ := (hz'.and ht).exists
    rw [← hg, ← hg']
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨(f y).toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal (show f y ≠ ⊤ from hfin.ne), ← withDensity_const,
    ← withDensity_congr_ae hc]
  exact (μ.withDensity_rnDeriv_eq ν (absolutelyContinuous_of_le hle)).symm

omit [T2Space G] in
private theorem compare_invariant (x : G) (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν]
    (hi : ConjugacyInvariant μ) (hμ : ∀ᵐ y ∂μ, IsConj x y) (hν : ν ≠ 0)
    (hj : ConjugacyInvariant ν) (hx : ∀ᵐ y ∂ν, IsConj x y) :
    ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν ∧ (c ≠ 0 ↔ μ ≠ 0) := by
  by_cases he : μ = 0
  · exact ⟨0, by simp [he], by simp [he]⟩
  have hn : μ + ν ≠ 0 := fun e => hν (le_bot_iff.mp ((show ν ≤ μ + ν from (Measure.le_add_left le_rfl)).trans_eq e))
  have hh : ∀ᵐ y ∂μ + ν, IsConj x y := ae_add_measure_iff.mpr ⟨hμ, hx⟩
  have hsum : ConjugacyInvariant (μ + ν) := by
    intro g
    have hm : Measurable (fun y => g⁻¹ * y * g) := (measurable_const.mul measurable_id).mul measurable_const
    rw [Measure.map_add _ _ hm, hi g, hj g]
  obtain ⟨a, ha⟩ := invariant_density x μ (μ + ν) hn hh hi hsum (Measure.le_add_right le_rfl)
  obtain ⟨b, hb⟩ := invariant_density x ν (μ + ν) hn hh hj hsum (Measure.le_add_left le_rfl)
  have ha' : a ≠ 0 := fun e => he (by simpa [e] using ha)
  have hb' : b ≠ 0 := fun e => hν (by simpa [e] using hb)
  refine ⟨a * b⁻¹, ?_, iff_of_true (mul_ne_zero ha' (inv_ne_zero hb')) he⟩
  calc
    μ = (a : ℝ≥0∞) • (μ + ν) := ha
    _ = ((↑(a * b⁻¹) : ℝ≥0∞) • ((b : ℝ≥0∞) • (μ + ν))) := by
      rw [smul_smul, ← ENNReal.coe_mul, inv_mul_cancel_right₀ hb']
    _ = _ := by rw [← hb]

private theorem embedding_of_compact_cover {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SigmaCompactSpace X] {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) :
    MeasurableEmbedding f := by
  refine ⟨hi, hf.measurable, fun s hs => ?_⟩
  let K := compactCovering X
  have he : f '' s = ⋃ n, (fun x : K n => f x.val) '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering x
      exact Set.mem_iUnion.mpr ⟨n, ⟨x, hn⟩, hx, rfl⟩
    · intro h
      obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨x.val, hx, rfl⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
  have h : Topology.IsClosedEmbedding (fun x : K n => f x.val) :=
    (hf.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
  exact h.measurableEmbedding.measurableSet_image' (hs.preimage measurable_subtype_coe)

private theorem orbit_embedding (x : G) :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))
    let p := twistedOrbitFunction (MonoidHom.id G) x id
    MeasurableEmbedding p ∧ Set.range p = {y | IsConj x y} := by
  let H := twistedCentralizer (MonoidHom.id G) x
  have hH : IsClosed (H : Set G) := by
    change IsClosed {g : G | g⁻¹ * x * g = x}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) := leftQuotient_secondCountableTopology H
  let := borel (LeftQuotient H)
  have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let p : LeftQuotient H → G := twistedOrbitFunction (MonoidHom.id G) x id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have hinj : Function.Injective p := by
    intro a b
    induction a using Quotient.inductionOn with
    | h g =>
      induction b using Quotient.inductionOn with
      | h k =>
        intro h
        apply Quotient.sound
        change QuotientGroup.rightRel (twistedCentralizer (MonoidHom.id G) x) g k
        rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer]
        change twistedConj (MonoidHom.id G) g x = twistedConj (MonoidHom.id G) k x at h
        change twistedConj (MonoidHom.id G) (k * g⁻¹) x = x
        rw [← twistedConj_mul, ← h, twistedConj_mul, mul_inv_cancel, twistedConj_one]
  refine ⟨embedding_of_compact_cover hp hinj, ?_⟩
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h g => exact isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]; rfl⟩
  · intro h
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact ⟨Quotient.mk _ g⁻¹, by change (g⁻¹)⁻¹ * x * g⁻¹ = _; rw [inv_inv]⟩

/-- Comparison first on the group and then with the stabilizer quotient. -/
theorem conjugacyMeasure : ConjugacyMeasureStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ x μ _ hi
  constructor
  · intro hμ ν _ hν hj hx
    exact compare_invariant x μ ν hi hμ hν hj hx
  let H := twistedCentralizer (MonoidHom.id G) x
  let := borel (LeftQuotient H)
  let p := twistedOrbitFunction (MonoidHom.id G) x id
  obtain ⟨hp, hr⟩ := orbit_embedding x
  have hs : MeasurableSet {y | IsConj x y} := hr ▸ hp.measurableSet_range
  refine ⟨hs, fun m => ⟨hp, ?_⟩⟩
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) := leftQuotient_secondCountableTopology H
  have : m.ν.Regular := m.regular
  have : SigmaFinite (m.ν.map p) := hp.sigmaFinite_map
  have hinv : ConjugacyInvariant (m.ν.map p) := by
    intro g
    let t := Langlands.Induction.quotientRight H g
    have h : (fun y => g⁻¹ * y * g) ∘ p = p ∘ t := by
      funext q
      induction q using Quotient.inductionOn with
      | h k => exact twistedConj_mul (MonoidHom.id G) k g x
    have hm : Measurable (fun y => g⁻¹ * y * g) := (measurable_const.mul measurable_id).mul measurable_const
    rw [Measure.map_map hm hp.measurable, h, ← Measure.map_map hp.measurable (m.invariant g).measurable,
      (m.invariant g).map_eq]
  have hrinv : ConjugacyInvariant (μ.restrict {y | IsConj x y}) := by
    intro g
    have hm : Measurable (fun y => g⁻¹ * y * g) := (measurable_const.mul measurable_id).mul measurable_const
    have h := Measure.restrict_map (μ := μ) hm hs
    have he : (fun y => g⁻¹ * y * g) ⁻¹' {y | IsConj x y} = {y | IsConj x y} := by
      ext y
      have hk : IsConj y (g⁻¹ * y * g) := isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩
      exact ⟨fun ha => ha.trans hk.symm, fun ha => ha.trans hk⟩
    rw [hi g, he] at h
    exact h.symm
  have hx : ∀ᵐ y ∂m.ν.map p, IsConj x y := by
    rw [ae_map_iff hp.measurable.aemeasurable hs]
    filter_upwards with q
    exact (Set.ext_iff.mp hr (p q)).mp ⟨q, rfl⟩
  obtain ⟨c, hc, hc'⟩ := compare_invariant x _ _ hrinv (ae_restrict_mem hs)
    ((map_ne_zero_iff hp.measurable.aemeasurable).mpr m.nonzero) hinv hx
  exact ⟨c, hc, hc'.trans (not_congr Measure.restrict_eq_zero)⟩

end Langlands.Stabilization.Geometric
