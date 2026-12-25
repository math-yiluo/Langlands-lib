import Langlands.Endoscopy.Tempered.OrbitSupportStatement
import Langlands.Analysis.Local.QuotientMass
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

/-! # Positive mass and support of a convergent orbital integral -/

noncomputable section
open scoped Topology ENNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration ActionOrbital
  HarmonicAnalysis HarmonicAnalysis.Distribution Hecke.TestFunction

universe g y

/-- The image of a compatible measure under the orbit map has finite mass
on compact sets and full support on the orbit closure. -/
theorem orbitSupport : OrbitSupportStatement.{g,y} := by
  intro G _ _ _ _ X _ _ _ _ _ _ _ _ x H _ _ _ _ dg dh _ ν hν hi D hD
  let p := orbitFunction G x id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    exact continuous_inv.smul (continuous_const (y := x))
  have hχ {U : Set X} (hu : IsClopen U) (hc : IsCompact U) :
      orbitFunction G x (characteristic hu hc) = (p ⁻¹' U).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change U.indicator (fun _ => (1 : ℂ)) (g⁻¹ • x) = _
      by_cases h : g⁻¹ • x ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ p ⁻¹' U from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ p ⁻¹' U from h)]
  have hfin {U : Set X} (hu : IsClopen U) (hc : IsCompact U) : ν (p ⁻¹' U) < ∞ := by
    have h := hi (characteristic hu hc)
    rw [hχ hu hc, integrable_indicator_iff (hp.measurable hu.isOpen.measurableSet),
      integrableOn_const_iff] at h
    simpa using h
  have hloc : IsLocallyFiniteMeasure (ν.map p) := by
    constructor
    intro y
    obtain ⟨U, hc, hu, hy, _⟩ := exists_compact_clopen (Filter.univ_mem : Set.univ ∈ 𝓝 y)
    refine ⟨U, hu.isOpen.mem_nhds hy, ?_⟩
    rw [Measure.map_apply hp.measurable hu.isOpen.measurableSet]
    exact hfin hu hc
  have hpos : IsOpenPosMeasure ν := hν.isOpenPosMeasure
  have htest (y : X) (hy : y ∈ orbit G x) (U : Set X) (hu : U ∈ 𝓝 y) :
      ∃ f : SchwartzBruhat X, D f = 1 ∧ Function.support f ⊆ U := by
    obtain ⟨V, hc, hv, hyV, hvU⟩ := exists_compact_clopen hu
    have hne : (p ⁻¹' V).Nonempty := by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hy
      refine ⟨leftQuotientMap H g⁻¹, ?_⟩
      change (g⁻¹)⁻¹ • x ∈ V
      rwa [inv_inv]
    have hn : ν.real (p ⁻¹' V) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨((hv.isOpen.preimage hp).measure_pos ν hne).ne', (hfin hv hc).ne⟩
    let f := characteristic hv hc
    have hm : D f ≠ 0 := by
      rw [hD, orbitalIntegral, hχ hv hc, integral_indicator_const _ (hp.measurable hv.isOpen.measurableSet),
        Complex.real_smul, mul_one]
      exact_mod_cast hn
    refine ⟨(D f)⁻¹ • f, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm], ?_⟩
    intro z hz
    apply hvU
    by_contra h
    apply hz
    change (D f)⁻¹ * V.indicator (fun _ => (1 : ℂ)) z = 0
    rw [Set.indicator_of_notMem h, mul_zero]
  have hs : D ∈ supportedOn (closure (orbit G x)) := by
    intro φ hφ
    rw [hD, orbitalIntegral]
    have hz : orbitFunction G x φ = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ g => exact hφ _ (subset_closure (mem_orbit_iff.mpr ⟨g⁻¹, rfl⟩))
    rw [hz]
    exact integral_zero _ _
  refine ⟨inferInstanceAs (IsFiniteMeasureOnCompacts (ν.map p)), ?_, hs,
    Set.Subset.antisymm (support_subset_of_mem_supportedOn isClosed_closure hs) ?_, htest⟩
  · intro g
    apply LinearMap.ext
    intro f
    rw [pushforward_apply, hD, hD, orbitalIntegral, orbitalIntegral]
    have he : orbitFunction G x (pullback (Homeomorph.smul g) f) =
        orbitFunction G x f ∘ rightTranslate H g⁻¹ := by
      funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        change f (g • a⁻¹ • x) = f ((a * g⁻¹)⁻¹ • x)
        rw [mul_inv_rev, inv_inv, mul_smul]
    rw [he]
    exact (hν.right_invariant g⁻¹).integral_comp
      (rightTranslate H g⁻¹).isOpenEmbedding.measurableEmbedding _
  · apply closure_minimal _ (isClosed_support D)
    intro y hy
    by_contra h
    obtain ⟨f, hf, hu⟩ := htest y hy _ ((isClosed_support D).isOpen_compl.mem_nhds h)
    have hz : D f = 0 := mem_supportedOn_support D f fun z hz =>
      Classical.byContradiction fun hn => hu hn hz
    exact one_ne_zero (hf.symm.trans hz)

end Langlands.Endoscopy.Tempered
