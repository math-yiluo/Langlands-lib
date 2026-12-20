import Langlands.Endoscopy.Tempered.OrbitConvergenceStatement
import Langlands.Analysis.Local.ModularQuotientAveraging
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Construction of a distribution from a cocompact orbital slice -/

noncomputable section
open scoped ENNReal NNReal
namespace Langlands.Endoscopy.Tempered
open Function MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis
  ActionOrbital Set _root_.Topology

universe g y
namespace OrbitConvergence

private theorem exists_normalizingFunction_compact_carrier
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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

private theorem orbit_injective {G : Type g} [Group G] {X : Type y} [MulAction G X] (x : X) :
    Injective (orbitFunction G x id) := by
  intro q r
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      intro he
      change a⁻¹ • x = b⁻¹ • x at he
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change (b * a⁻¹) • x = x
      rw [mul_smul, he, smul_inv_smul]

private theorem embedding {Q : Type g} {X : Type y} [TopologicalSpace Q] [SigmaCompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {e : Q → X} (hc : Continuous e) (hi : Injective e) :
    MeasurableEmbedding e := by
  refine ⟨hi, hc.measurable, ?_⟩
  intro S hS
  have heq : e '' S = ⋃ n, (fun q : compactCovering Q n => e q) '' (Subtype.val ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨n,hn⟩ := exists_mem_compactCovering q
      exact mem_iUnion.mpr ⟨n,⟨q,hn⟩,hq,rfl⟩
    · intro h
      obtain ⟨n,q,hq,rfl⟩ := mem_iUnion.mp h
      exact ⟨q.val,hq,rfl⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  let _ := isCompact_iff_compactSpace.mp (isCompact_compactCovering Q n)
  have hh : IsClosedEmbedding (fun q : compactCovering Q n => e q) :=
    (hc.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
  exact hh.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hS)

private theorem distribution {G : Type g} [Group G] {X : Type y} [TopologicalSpace X]
    [MulAction G X] (x : X) [MeasurableSpace (LeftQuotient (stabilizer G x))]
    (ν : Measure (LeftQuotient (stabilizer G x)))
    (h : ∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν) :
    ∃ D : Distribution X, ∀ f : SchwartzBruhat X, D f = orbitalIntegral G x ν f := by
  refine ⟨{ toFun := fun f => orbitalIntegral G x ν f
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro f k
    unfold orbitalIntegral
    rw [← integral_add (h f) (h k)]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  · intro c f
    change orbitalIntegral G x ν (c • f : SchwartzBruhat X) = c • orbitalIntegral G x ν f
    unfold orbitalIntegral
    rw [← integral_smul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl

end OrbitConvergence
open OrbitConvergence

set_option maxHeartbeats 800000 in
/-- Average the relatively invariant measure and compare with the specified
quotient measure to obtain absolute convergence. -/
theorem orbitConvergence : OrbitConvergenceStatement.{g,y} := by
  intro G _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ x P hP _ _ _ _ σ _ hσ₀ horb hCov H
    _ _ _ _ _ μG _ _ μH _ _ ν hν
  suffices h : ∀ f : SchwartzBruhat X, Integrable (orbitFunction G x f) ν from
    ⟨h, distribution x ν h⟩
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology ↥(P : Set G))
  let μP : Measure P := haar
  obtain ⟨ρ, C, hρc, hCc, hSupp, hρ⟩ :=
    exists_normalizingFunction_compact_carrier P hP μP.inv
  let d : G → ℝ≥0∞ := fun g => ρ g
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
    have hZ (g : G) : d g = 0 := by
      exact ENNReal.coe_eq_zero.mpr (notMem_support.mp (by simp [hEmpty]))
    have hN := hρ.lintegral_eq_one (1 : G)
    change (∫⁻ p : P, d (p.val * 1) ∂μP.inv) = 1 at hN
    simp [hZ] at hN
  have hσ : σ univ ≠ 0 := measure_univ_ne_zero.mpr hσ₀
  let a : G × X → X := fun z => z.1⁻¹ • z.2
  have hac : Continuous a := continuous_fst.inv.smul continuous_snd
  let M := (m.prod σ).map a
  have hInt (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂M = ∫⁻ g, d g * ∫⁻ y, f (a (g, y)) ∂σ ∂μG := by
    have hj : Measurable (fun z : G × X => f (a z)) := hf.comp hac.measurable
    rw [show M = (m.prod σ).map a from rfl, lintegral_map hf hac.measurable,
      lintegral_prod _ hj.aemeasurable]
    exact lintegral_withDensity_eq_lintegral_mul μG hρ.measurable hj.lintegral_prod_right'
  have hMpres (k : G) : M.map (Homeomorph.smul k⁻¹) = M := by
    apply Measure.ext_of_lintegral
    intro f hf
    let φ : G → ℝ≥0∞ := fun g => ∫⁻ y, f (a (g, y)) ∂σ
    have hmφ : Measurable φ := (hf.comp hac.measurable).lintegral_prod_right'
    have hMod (p : P) (g : G) : φ (p.val * g) = (modularCharacter p : ℝ≥0∞) * φ g := by
      have he (y : X) : a (p.val * g, y) = a (g, p.val⁻¹ • y) := by
        simp only [a, mul_inv_rev, mul_smul]
      have hh : Measurable (fun y : X => f (a (g, y))) :=
        hf.comp (hac.comp (continuous_const.prodMk continuous_id)).measurable
      unfold φ
      simp_rw [he]
      have hp : Measurable (fun y : X => p.val⁻¹ • y) := (continuous_const.smul continuous_id).measurable
      rw [← lintegral_map hh hp, hCov,
        lintegral_smul_measure]
      rfl
    have hChange (g : G) (y : X) : Homeomorph.smul k⁻¹ (a (g, y)) = a (g * k, y) := by
      change k⁻¹ • (g⁻¹ • y) = (g * k)⁻¹ • y
      rw [mul_inv_rev, mul_smul]
    rw [lintegral_map hf (Homeomorph.smul k⁻¹).continuous.measurable,
      hInt (fun z => f (Homeomorph.smul k⁻¹ z))
        (hf.comp (Homeomorph.smul k⁻¹).continuous.measurable), hInt _ hf]
    simp_rw [hChange]
    exact lintegral_modularEquivariant_mul_right P μG μP hmφ hMod hρ k
  have hComp : IsFiniteMeasureOnCompacts M := by
    constructor
    intro K hK
    let D := (fun z : G × X => z.1 • z.2) '' (C ×ˢ K)
    have hDc : IsCompact D := (hCc.prod hK).image (continuous_fst.smul continuous_snd)
    have hSub : a ⁻¹' K ⊆ (C ×ˢ D) ∪ (Cᶜ ×ˢ univ) := by
      rintro ⟨g, y⟩ hy
      by_cases hg : g ∈ C
      · refine Or.inl ⟨hg, ⟨(g, a (g, y)), ⟨hg, hy⟩, ?_⟩⟩
        exact smul_inv_smul g y
      · exact Or.inr ⟨hg, mem_univ y⟩
    rw [show M = (m.prod σ).map a from rfl, Measure.map_apply hac.measurable hK.isClosed.measurableSet]
    apply lt_of_le_of_lt ((measure_mono hSub).trans (measure_union_le _ _))
    rw [Measure.prod_prod, Measure.prod_prod, hmOutside, zero_mul, add_zero]
    exact ENNReal.mul_lt_top hCc.measure_lt_top hDc.measure_lt_top
  have hH : IsClosed (H : Set G) :=
    isClosed_eq (continuous_id.smul (continuous_const (y := x))) continuous_const
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let e := orbitFunction G x id
  have hec : Continuous e := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    exact continuous_inv.smul (continuous_const (y := x))
  have he : MeasurableEmbedding e := embedding hec (orbit_injective x)
  have hOutside : M (range e)ᶜ = 0 := by
    rw [show M = (m.prod σ).map a from rfl,
      Measure.map_apply hac.measurable he.measurableSet_range.compl]
    apply measure_mono_null (t := univ ×ˢ (orbit G x)ᶜ)
    · intro z hz
      refine ⟨mem_univ _, fun h => hz ?_⟩
      obtain ⟨g,hg⟩ := h
      change g • x = z.2 at hg
      refine ⟨leftQuotientMap H (g⁻¹ * z.1), ?_⟩
      change (g⁻¹ * z.1)⁻¹ • x = z.1⁻¹ • z.2
      rw [mul_inv_rev, inv_inv, mul_smul, hg]
    · rw [Measure.prod_prod, show σ (orbit G x)ᶜ = 0 from ae_iff.mp horb, mul_zero]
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
  have hν'Inv (g : G) : MeasurePreserving (rightTranslate H g) ν' ν' := by
    refine ⟨(rightTranslate H g).continuous.measurable, he.map_injective ?_⟩
    have hE : e ∘ rightTranslate H g = Homeomorph.smul g⁻¹ ∘ e := by
      funext q
      induction q using Quotient.inductionOn with
      | _ k =>
        change (k * g)⁻¹ • x = g⁻¹ • (k⁻¹ • x)
        rw [mul_inv_rev, mul_smul]
    rw [Measure.map_map he.measurable (rightTranslate H g).continuous.measurable,
      hE, ← Measure.map_map (Homeomorph.smul g⁻¹).continuous.measurable he.measurable,
      heMap, hMpres]
  let : ν.Regular := hν.regular
  obtain ⟨c, _, hc⟩ := exists_pos_smul_eq_of_rightInvariant_quotient
    H hH μH ν ν' hν.nonzero hν'Ne hν.right_invariant hν'Inv
  intro f
  have hMap : MeasurePreserving e ν' M := ⟨he.measurable, heMap⟩
  have hf : Integrable (fun q => (f : X → ℂ) (e q)) ν' :=
    hMap.integrable_comp_of_integrable (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hEq : orbitFunction G x f = fun q => (f : X → ℂ) (e q) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g => rfl
  rw [hEq, hc]
  exact hf.smul_measure ENNReal.ofReal_ne_top

end Langlands.Endoscopy.Tempered
