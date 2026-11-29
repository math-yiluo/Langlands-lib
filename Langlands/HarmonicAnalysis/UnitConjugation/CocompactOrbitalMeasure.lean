import Langlands.Analysis.Local.ModularQuotientAveraging
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugacyOrbitTopology

/-! # Convergence from a cocompact orbital slice with the parabolic modulus -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology
open scoped ENNReal NNReal

universe u v

private theorem exists_normalizingFunction_compact_carrier
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P : Subgroup G) (hP : IsClosed (P : Set G)) [CompactSpace (LeftQuotient P)]
    [MeasurableSpace P] [BorelSpace P] (μP : Measure P) [μP.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μP] [μP.IsOpenPosMeasure] :
    ∃ (ρ : G → ℝ≥0) (C : Set G), Continuous ρ ∧ IsCompact C ∧
      support ρ ⊆ C ∧ IsNormalizingFunction P μP (fun g => (ρ g : ℝ≥0∞)) := by
  obtain ⟨D, hDc, hD⟩ := leftQuotient_exists_isCompact_image P hP isCompact_univ
  obtain ⟨ρ, hρc, hρ, hCompact⟩ := exists_continuous_isNormalizingFunction P hP μP
  obtain ⟨C, hCc, hC⟩ := hCompact D hDc
  refine ⟨ρ, C, hρc, hCc, ?_, hρ⟩
  intro g hg
  obtain ⟨d, hd, hgd⟩ := hD.symm ▸ (mem_univ (leftQuotientMap P g))
  have hp : g * d⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact hgd)
  let p : P := ⟨g * d⁻¹, hp⟩
  have he : p.val * d = g := by change g * d⁻¹ * d = g; simp [mul_assoc]
  exact he ▸ hC p d hd (he.symm ▸ hg)

section Convergence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include F in
/-- The cocompact slice construction proves orbital integrability when the restriction
of the slice measure to the orbit in the slice transforms by the parabolic modulus. -/
theorem orbitalIntegralConverges_of_cocompactSlice
    (x : A) (P : Subgroup Aˣ) (hP : IsClosed (P : Set Aˣ))
    [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]
    [MeasurableSpace P] [BorelSpace P]
    (V : Set A) (hV : IsClosed V) (O : Set V) (hO : IsOpen O) (hOne : O.Nonempty)
    (hOrb : ∀ y ∈ O, (y : A) ∈ conjugationSaturation ({x} : Set A))
    (β : P → V ≃ₜ V)
    (hβ : ∀ (p : P) (y : V), (β p y : A) = conjugationHomeomorph p.val y.val)
    (μV : Measure V) [IsFiniteMeasureOnCompacts μV] [μV.IsOpenPosMeasure]
    (hCov : ∀ p : P, (μV.restrict O).map (β p⁻¹) =
      (modularCharacter p : ℝ≥0∞) • μV.restrict O)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν) :
    OrbitalIntegralConverges x ν := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology ↥(P : Set Aˣ))
  let μP : Measure P := haar
  obtain ⟨ρ, C, hρc, hCc, hSupp, hρ⟩ :=
    exists_normalizingFunction_compact_carrier P hP μP.inv
  let d : Aˣ → ℝ≥0∞ := fun g => ρ g
  let m := μG.withDensity d
  let : IsLocallyFiniteMeasure m := IsLocallyFiniteMeasure.withDensity_coe hρc
  have hmOutside : m Cᶜ = 0 := by
    rw [withDensity_apply _ hCc.isClosed.measurableSet.compl]
    rw [setLIntegral_congr_fun hCc.isClosed.measurableSet.compl
      (g := fun _ => 0) (fun g hg => by simp [d, notMem_support.mp (fun h => hg (hSupp h))]),
      lintegral_zero]
  have hmNe : m ≠ 0 := by
    intro hz
    have ha := (withDensity_eq_zero_iff hρ.measurable.aemeasurable).mp hz
    have hEmpty : support ρ = ∅ := by
      by_contra hEmpty
      have ho : IsOpen (support ρ) := isOpen_compl_singleton.preimage hρc
      have hposit := ho.measure_pos μG (nonempty_iff_ne_empty.mpr hEmpty)
      have hZero : μG (support ρ) = 0 := by
        simpa [Function.support, d] using ae_iff.mp ha
      exact hposit.ne' hZero
    have hZ (g : Aˣ) : d g = 0 := by
      exact ENNReal.coe_eq_zero.mpr (notMem_support.mp (by simp [hEmpty]))
    have hN := hρ.lintegral_eq_one (1 : Aˣ)
    change (∫⁻ p : P, d (p.val * 1) ∂μP.inv) = 1 at hN
    simp [hZ] at hN
  let σ := μV.restrict O
  have hσ : σ univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (hO.measure_pos μV hOne).ne'
  let a : Aˣ × V → A := fun z => conjugationHomeomorph z.1⁻¹ z.2.val
  have hac : Continuous a := by
    change Continuous fun z : Aˣ × V => ↑z.1⁻¹ * z.2.val * (z.1 : A)
    exact ((Units.continuous_coe_inv.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul (Units.continuous_val.comp continuous_fst)
  let M := (m.prod σ).map a
  have hInt (f : A → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂M = ∫⁻ g, d g * ∫⁻ y, f (a (g, y)) ∂σ ∂μG := by
    have hj : Measurable (fun z : Aˣ × V => f (a z)) := hf.comp hac.measurable
    rw [show M = (m.prod σ).map a from rfl, lintegral_map hf hac.measurable,
      lintegral_prod _ hj.aemeasurable]
    exact lintegral_withDensity_eq_lintegral_mul μG hρ.measurable hj.lintegral_prod_right'
  have hMpres (k : Aˣ) : M.map (conjugationHomeomorph k⁻¹) = M := by
    apply Measure.ext_of_lintegral
    intro f hf
    let φ : Aˣ → ℝ≥0∞ := fun g => ∫⁻ y, f (a (g, y)) ∂σ
    have hmφ : Measurable φ := (hf.comp hac.measurable).lintegral_prod_right'
    have hMod (p : P) (g : Aˣ) : φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g := by
      have he (y : V) : a (p.val * g, y) = a (g, β p⁻¹ y) := by
        change conjugationHomeomorph (p.val * g)⁻¹ y.val =
          conjugationHomeomorph g⁻¹ (β p⁻¹ y).val
        rw [hβ, mul_inv_rev, conjugationHomeomorph_mul]
        rfl
      have hh : Measurable (fun y : V => f (a (g, y))) :=
        hf.comp (hac.comp (continuous_const.prodMk continuous_id)).measurable
      unfold φ
      simp_rw [he]
      rw [← lintegral_map hh (β p⁻¹).continuous.measurable, hCov, lintegral_smul_measure]
      rfl
    have hChange (g : Aˣ) (y : V) : conjugationHomeomorph k⁻¹ (a (g, y)) = a (g * k, y) := by
      change conjugationHomeomorph k⁻¹ (conjugationHomeomorph g⁻¹ y.val) =
        conjugationHomeomorph (g * k)⁻¹ y.val
      rw [mul_inv_rev, conjugationHomeomorph_mul]
    rw [lintegral_map hf (conjugationHomeomorph k⁻¹).continuous.measurable,
      hInt (fun z => f (conjugationHomeomorph k⁻¹ z))
        (hf.comp (conjugationHomeomorph k⁻¹).continuous.measurable), hInt _ hf]
    simp_rw [hChange]
    exact lintegral_modularEquivariant_mul_right P μG μP hmφ hMod hρ k
  have hComp : IsFiniteMeasureOnCompacts M := by
    constructor
    intro K hK
    have hdC : Continuous fun z : Aˣ × A => conjugationHomeomorph z.1 z.2 :=
      ((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
        (Units.continuous_coe_inv.comp continuous_fst)
    let D : Set V := Subtype.val ⁻¹' ((fun z : Aˣ × A => conjugationHomeomorph z.1 z.2) ''
      (C ×ˢ K))
    have hDc : IsCompact D := hV.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hCc.prod hK).image hdC)
    have hSub : a ⁻¹' K ⊆ (C ×ˢ D) ∪ (Cᶜ ×ˢ univ) := by
      rintro ⟨g, y⟩ hy
      by_cases hg : g ∈ C
      · refine Or.inl ⟨hg, ⟨(g, a (g, y)), ⟨hg, hy⟩, ?_⟩⟩
        change conjugationHomeomorph g (conjugationHomeomorph g⁻¹ y.val) = y.val
        rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
      · exact Or.inr ⟨hg, mem_univ y⟩
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply hac.measurable hK.isClosed.measurableSet]
    apply lt_of_le_of_lt ((measure_mono hSub).trans (measure_union_le _ _))
    rw [Measure.prod_prod, Measure.prod_prod, hmOutside, zero_mul, add_zero]
    exact ENNReal.mul_lt_top hCc.measure_lt_top hDc.measure_lt_top
  let H := conjugationCentralizer x
  have hH : IsClosed (H : Set Aˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set Aˣ))
  let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let S := conjugationSaturation ({x} : Set A)
  let e₀ := conjugationOrbitHomeomorph F x
  let e : LeftQuotient H → A := fun q => (e₀ q).val
  have hS : MeasurableSet S := by
    obtain ⟨U, K, hU, hK, hEq⟩ := isLocallyClosed_conjugationOrbit F x
    rw [show S = U ∩ K from hEq]
    exact hU.measurableSet.inter hK.measurableSet
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe hS).comp e₀.measurableEmbedding
  have hec : Continuous e := continuous_subtype_val.comp e₀.continuous
  have heRange : range e = S := by
    ext z
    exact ⟨fun ⟨q, hq⟩ => hq ▸ (e₀ q).property,
      fun hz => ⟨e₀.symm ⟨z, hz⟩, congrArg Subtype.val (e₀.apply_symm_apply _)⟩⟩
  have hOutside : M (range e)ᶜ = 0 := by
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply hac.measurable he.measurableSet_range.compl]
    apply measure_mono_null (t := univ ×ˢ Oᶜ)
    · intro z hz
      refine ⟨mem_univ _, fun h => hz ?_⟩
      rw [heRange]
      obtain ⟨g, b, hb, heq⟩ := mem_conjugationSaturation_iff.mp (hOrb z.2 h)
      exact mem_conjugationSaturation_iff.mpr ⟨z.1⁻¹ * g, b, hb, by
        change conjugationHomeomorph (z.1⁻¹ * g) b = a z
        rw [conjugationHomeomorph_mul]
        exact congrArg (conjugationHomeomorph z.1⁻¹) heq⟩
    · rw [Measure.prod_prod, Measure.restrict_apply hO.measurableSet.compl,
        compl_inter_self, measure_empty, mul_zero]
  let ν' := M.comap e
  let : IsFiniteMeasureOnCompacts M := hComp
  let : IsFiniteMeasureOnCompacts ν' := IsFiniteMeasureOnCompacts.comap' M hec he
  let : ν'.Regular := inferInstance
  have heMap : ν'.map e = M := by
    rw [show ν' = M.comap e from rfl, he.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hOutside)
  have hν'Ne : ν' ≠ 0 := by
    intro hz
    have hMz : M univ = 0 := by simp [← heMap, hz]
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply hac.measurable MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod] at hMz
    exact (mul_ne_zero (measure_univ_ne_zero.mpr hmNe) hσ) hMz
  have hν'Inv (g : Aˣ) : MeasurePreserving (rightTranslate H g) ν' ν' := by
    refine ⟨(rightTranslate H g).continuous.measurable, he.map_injective ?_⟩
    have hE : e ∘ rightTranslate H g = conjugationHomeomorph g⁻¹ ∘ e := by
      funext q
      induction q using Quotient.inductionOn with
      | _ k =>
        change conjugationHomeomorph (k * g)⁻¹ x =
          conjugationHomeomorph g⁻¹ (conjugationHomeomorph k⁻¹ x)
        rw [mul_inv_rev, conjugationHomeomorph_mul]
    rw [Measure.map_map he.measurable (rightTranslate H g).continuous.measurable,
      hE, ← Measure.map_map (conjugationHomeomorph g⁻¹).continuous.measurable he.measurable,
      heMap, hMpres]
  let : ν.Regular := hν.regular
  obtain ⟨c, _, hc⟩ := exists_pos_smul_eq_of_rightInvariant_quotient
    H hH μH ν ν' hν.nonzero hν'Ne hν.right_invariant hν'Inv
  intro f
  have hMap : MeasurePreserving e ν' M := ⟨he.measurable, heMap⟩
  have hf : Integrable (fun q => (f : A → ℂ) (e q)) ν' :=
    hMap.integrable_comp_of_integrable (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hEq : orbitalIntegrand x f = fun q => (f : A → ℂ) (e q) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g => change _ = f (conjugationHomeomorph g⁻¹ x); simp
  rw [hEq, hc]
  exact hf.smul_measure ENNReal.ofReal_ne_top

end Convergence

/-- Convergence of orbital integrals from a cocompact slice with relatively invariant measure. -/
def CocompactOrbitalMeasureStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (x : A) (P : Subgroup Aˣ), IsClosed (P : Set Aˣ) →
    ∀ [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)] [MeasurableSpace P] [BorelSpace P]
      (V : Set A), IsClosed V →
      ∀ O : Set V, IsOpen O → O.Nonempty →
      (∀ y ∈ O, (y : A) ∈ conjugationSaturation ({x} : Set A)) →
      ∀ (β : P → V ≃ₜ V),
      (∀ (p : P) (y : V), (β p y : A) = conjugationHomeomorph p.val y.val) →
      ∀ (μV : Measure V) [IsFiniteMeasureOnCompacts μV] [μV.IsOpenPosMeasure],
      (∀ p : P, (μV.restrict O).map (β p⁻¹) =
        (modularCharacter p : ℝ≥0∞) • μV.restrict O) →
      ∀ (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
        (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
        [BorelSpace (LeftQuotient (conjugationCentralizer x))]
        (ν : Measure (LeftQuotient (conjugationCentralizer x))),
        IsCompatible (conjugationCentralizer x) μG μH ν → OrbitalIntegralConverges x ν

theorem cocompactOrbitalMeasure : CocompactOrbitalMeasureStatement.{u, v} := by
  intro F _ _ _ _ A _ _ _ _ _ _ _ _ _ _ x P hP _ _ _ _ V hV O hO hOne hOrb β hβ μV _ _
    hCov μG _ _ μH _ _ _ _ ν hν
  exact orbitalIntegralConverges_of_cocompactSlice (F := F) x P hP V hV O hO hOne hOrb β hβ
    μV hCov μG μH ν hν

end Langlands.HarmonicAnalysis.UnitConjugation
