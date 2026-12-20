import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Analysis.Local.QuotientMass
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.LocalCharacter

/-! # From stabilizer quotients to regular orbital measures -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation QuotientIntegration ActionOrbital MulAction Set
open JacquetLanglands

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y] [CompactOpenExhaustion Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {x : Y} {D : Distribution Y}

/-- Descend an integrable quotient formula to the ambient distribution and, when
locally closed, to the orbit itself. Keep the quotient measure for orbital separation. -/
theorem QuotientOrbital.descend (h : QuotientOrbital μ x D) :
    OrbitSupport G x D ∧ (IsLocallyClosed (orbit G x) → InvariantOrbital G x D) ∧
    ∃ (_ : MeasurableSpace (LeftQuotient (stabilizer G x)))
      (_ : OpensMeasurableSpace (LeftQuotient (stabilizer G x)))
      (ν : Measure (LeftQuotient (stabilizer G x))),
      IsFiniteMeasureOnCompacts (ν.map (orbitFunction G x id)) ∧ ν ≠ 0 ∧
      ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G x ν f := by
  obtain ⟨m, hm, ν, ⟨ms, bs, mm, ds, hd, hr, hc⟩, hint, hD⟩ := h
  have := hc.isOpenPosMeasure
  let p := orbitFunction G x id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap (stabilizer G x)).isQuotientMap.continuous_iff.mpr
    exact continuous_inv.smul (continuous_const (y := x))
  have hp' (q) : p q ∈ orbit G x := by
    induction q using Quotient.inductionOn with
    | _ a => exact mem_orbit_iff.mpr ⟨a⁻¹, rfl⟩
  have hcomp (f : SchwartzBruhat Y) : orbitFunction G x f = f ∘ p := by
    funext q
    induction q using Quotient.inductionOn with
    | _ a => rfl
  have hright (g : G) (q) : p (rightTranslate (stabilizer G x) g⁻¹ q) = g • p q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      change (a * g⁻¹)⁻¹ • x = g • a⁻¹ • x
      rw [mul_inv_rev, inv_inv, mul_smul]
  have hchar (U : Set Y) (hU : IsClopen U) (hK : IsCompact U) :
      orbitFunction G x (Hecke.TestFunction.characteristic hU hK) =
        (p ⁻¹' U).indicator (fun _ => (1 : ℂ)) := by
    rw [hcomp]
    funext q
    exact (Set.indicator_comp_right p (s := U) (g := fun _ => (1 : ℂ)) (x := q)).symm
  have hfinite : IsFiniteMeasureOnCompacts (ν.map p) := by
    constructor
    intro K hK
    obtain ⟨U, hu, ho, hKU⟩ := CompactOpenExhaustion.exists_superset K hK
    refine (measure_mono hKU).trans_lt ?_
    rw [Measure.map_apply hp.measurable ho.measurableSet]
    have hi := hint (Hecke.TestFunction.characteristic ⟨hu.isClosed, ho⟩ hu)
    rw [hchar (U : Set Y) ⟨hu.isClosed, ho⟩ hu, integrable_indicator_iff (ho.preimage hp).measurableSet,
      integrableOn_const_iff] at hi
    exact hi.resolve_left (by simp)
  have hcongr (f : SchwartzBruhat Y) : D f = ∫ q, f (p q) ∂ν := by
    rw [hD, orbitalIntegral, hcomp]
    rfl
  refine ⟨⟨Set.Subset.antisymm ?_ (closure_minimal ?_ (isClosed_support D)), ?_⟩, ?_,
    m, inferInstance, ν, hfinite, hc.nonzero, hD⟩
  · apply support_subset_of_mem_supportedOn isClosed_closure
    intro f hf
    rw [hcongr]
    simp_rw [fun q => hf (p q) (subset_closure (hp' q)), integral_zero]
  · intro y hy
    by_contra hnot
    obtain ⟨U, hu, ho, hyU, hsub⟩ :=
      exists_isCompact_isClopen_subset (isClosed_support D).isOpen_compl hnot
    have hzero := mem_supportedOn_support D (Hecke.TestFunction.characteristic ho hu)
      (fun z hz => Set.indicator_of_notMem (fun h => hsub h hz) _)
    have hpos : 0 < ν (p ⁻¹' U) := by
      obtain ⟨a, rfl⟩ := mem_orbit_iff.mp hy
      apply (ho.2.preimage hp).measure_pos ν
      refine ⟨leftQuotientMap _ a⁻¹, ?_⟩
      change (a⁻¹)⁻¹ • x ∈ U
      rwa [inv_inv]
    have hlt : ν (p ⁻¹' U) < ⊤ := by
      rw [← Measure.map_apply hp.measurable ho.2.measurableSet]
      exact hu.measure_lt_top
    rw [hD, orbitalIntegral, hchar, integral_indicator (ho.2.preimage hp).measurableSet,
      setIntegral_const] at hzero
    have hk := ENNReal.toReal_pos hpos.ne' hlt.ne
    exact hk.ne' (by simpa [Measure.real] using hzero)
  · intro g
    ext f
    change D (Hecke.TestFunction.pullback (Homeomorph.smul g) f) = D f
    rw [hcongr, hcongr]
    have he := (hc.right_invariant g⁻¹).integral_comp
      (rightTranslate (stabilizer G x) g⁻¹).toMeasurableEquiv.measurableEmbedding
      (fun q => f (p q))
    simp only [hright] at he
    exact he
  · intro hloc
    let W := orbit G x
    let u : LeftQuotient (stabilizer G x) → W := fun q => ⟨p q, hp' q⟩
    have hu : Continuous u := hp.subtype_mk _
    refine ⟨hloc.locallyCompactSpace, inferInstance, ν.map u, ?_, ?_, ?_⟩
    · constructor
      intro K hK
      rw [Measure.map_apply hu.measurable hK.measurableSet]
      have hK' := hK.image (continuous_subtype_val (p := (· ∈ W)))
      have hlt : ν.map p (Subtype.val '' K) < ⊤ := hK'.measure_lt_top
      rw [Measure.map_apply hp.measurable hK'.measurableSet] at hlt
      exact (measure_mono (fun q hq => show p q ∈ Subtype.val '' K from
        ⟨u q, hq, rfl⟩)).trans_lt hlt
    · intro g
      have hsmul : Continuous (fun w : W => g • w) :=
        (continuous_const.smul continuous_subtype_val).subtype_mk _
      refine ⟨hsmul.measurable, ?_⟩
      rw [Measure.map_map hsmul.measurable hu.measurable,
        show (fun w : W => g • w) ∘ u = u ∘ rightTranslate (stabilizer G x) g⁻¹ from
          funext (fun q => Subtype.ext (hright g q).symm),
        ← Measure.map_map hu.measurable (hc.right_invariant g⁻¹).measurable,
        (hc.right_invariant g⁻¹).map_eq]
    · intro f
      rw [hcongr]
      exact (integral_map (μ := ν) hu.measurable.aemeasurable
        (f.continuous.comp (continuous_subtype_val (p := (· ∈ W)))).aestronglyMeasurable).symm
end

/-- The space of a germ model is totally disconnected in finite linear coordinates. -/
theorem GermModel.totallyDisconnectedSpace
    {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type*} {π : CharacterFamily G I} {O : Type*} [Fintype O]
    (A : GermModel ψ μ π O) : TotallyDisconnectedSpace A.Y := by
  have := LocalFieldTopology.totallyDisconnectedSpace F
  let b := (Module.finBasis F A.Y).equivFun
  have hb : Continuous b := IsModuleTopology.continuous_of_linearMap b.toLinearMap
  exact ⟨isTotallyDisconnected_of_image hb.continuousOn b.injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem quotientOrbits : QuotientOrbitsStatement := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ μ _ I π O _ A _ z N
    hN hreg hlow hopen hdist hsep hq hl
  let := t2Space_of_finiteDimensional F A.Y
  let := IsModuleTopology.isTopologicalAddGroup F A.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  let := secondCountableTopology_of_finiteDimensional F A.Y
  let := compactOpenExhaustion_of_finiteDimensional F A.Y
  have := A.totallyDisconnectedSpace
  have hr (a) := (hq a).descend
  have hl' (j) := ((hl j).descend).1
  refine ⟨?_, ?_, fun a => (hr a).1, hl', ?_⟩
  · choose m hm ν hν using fun a => (hr a).2.2
    exact ⟨inferInstance, m, hm, ν, fun a => (hν a).1, hdist,
      fun a => (hν a).2.1, fun a => (hν a).2.2⟩
  · intro a
    apply (hr a).2.1
    refine ⟨_, _, (hopen a).isOpen_compl, hN, ?_⟩
    ext y
    exact ⟨fun hy => ⟨fun h => h.2 hy, hreg a hy⟩,
      fun hy => Classical.byContradiction fun h => hy.1 ⟨hy.2, h⟩⟩
  · intro a
    have aux (y : A.Y) (hy : orbit G y ⊆ N) (hn : A.x a ∉ orbit G y) :
        A.x a ∉ closure (orbit G y) := by
      have hsub : orbit G y ⊆ N \ orbit G (A.x a) := by
        intro w hw
        refine ⟨hy hw, fun h => hn (orbit_eq_iff.mp ?_)⟩
        exact (orbit_eq_iff.mpr h).symm.trans (orbit_eq_iff.mpr hw)
      exact fun h => (closure_minimal hsub (hopen a) h).2 (mem_orbit_self _)
    constructor
    · intro b hba
      rw [(hr b).1.1]
      exact aux _ (hreg b) (fun h => hba (hdist a b h).symm)
    · intro j
      rw [(hl' j).1]
      exact aux _ (hlow j) (hsep a j)

end Langlands.Endoscopy.Generic
