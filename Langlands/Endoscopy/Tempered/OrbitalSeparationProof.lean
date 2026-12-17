import Langlands.Endoscopy.Tempered.OrbitalSeparationStatement
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Linear independence on Lie algebra tests -/

noncomputable section
open scoped Topology ENNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
  QuotientIntegration MulAction ActionOrbital

universe f y g o

namespace OrbitalSeparation

section Approximation
variable {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactOpenExhaustion Y]

private theorem between {K U : Set Y} (hc : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ V : Set Y, K ⊆ V ∧ IsCompact V ∧ IsOpen V ∧ V ⊆ U := by
  have localCover (x : Y) (hx : x ∈ K) :
      ∃ V : Set Y, x ∈ V ∧ IsOpen V ∧ IsCompact V ∧ V ⊆ U := by
    let e := Homeomorph.addLeft x
    obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_subset (e ⁻¹' U)
      ((ho.preimage e.continuous).mem_nhds (by simpa [e] using hu hx))
    exact ⟨e '' (L : Set Y), ⟨0, L.zero_mem, by simp [e]⟩, e.isOpenMap _ hLo,
      hLc.image e.continuous, Set.image_subset_iff.mpr hL⟩
  choose V hxV hVo hVc hVU using localCover
  obtain ⟨t, ht⟩ := hc.elim_nhds_subcover' V fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  exact ⟨⋃ x ∈ t, V x.1 x.2, ht, t.isCompact_biUnion fun _ _ => hVc _ _,
    isOpen_biUnion fun _ _ => hVo _ _, Set.iUnion₂_subset fun _ _ => hVU _ _⟩

/-- The finite relation on compact open tests extends to every compact set. -/
private theorem onCompact [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {O : Type o} [Fintype O]
    (m : O → Measure Y) [∀ i, IsFiniteMeasureOnCompacts (m i)] (c : O → ℂ)
    (h : ∀ U : Set Y, IsCompact U → IsOpen U → ∑ i, c i * ((m i).real U : ℂ) = 0)
    {K : Set Y} (hc : IsCompact K) : ∑ i, c i * ((m i).real K : ℂ) = 0 := by
  let N := {U : Set Y // K ⊆ U ∧ IsCompact U ∧ IsOpen U}
  have : Nonempty N := by
    obtain ⟨U, hu, huc, huo, -⟩ := between hc isOpen_univ (Set.subset_univ _)
    exact ⟨⟨U, hu, huc, huo⟩⟩
  have : IsCodirectedOrder N := by
    constructor
    intro A B
    exact ⟨⟨A.1 ∩ B.1, Set.subset_inter A.2.1 B.2.1, A.2.2.1.inter B.2.2.1,
      A.2.2.2.inter B.2.2.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  have lim (i : O) : Tendsto (fun U : N => (m i) U.1) atBot (𝓝 (m i K)) := by
    have hInf : (⨅ U : N, m i U.1) = m i K := by
      refine le_antisymm ?_ (le_iInf fun U => measure_mono U.2.1)
      rw [Set.measure_eq_iInf_isOpen K]
      refine le_iInf fun W => le_iInf fun hw => le_iInf fun hwo => ?_
      obtain ⟨V, hv, hvc, hvo, hvw⟩ := between hc hwo hw
      exact iInf_le_of_le (⟨V, hv, hvc, hvo⟩ : N) (measure_mono hvw)
    rw [← hInf]
    exact tendsto_atBot_iInf fun _ _ hab => measure_mono hab
  have hsum : Tendsto (fun U : N => ∑ i, c i * ((m i).real U.1 : ℂ)) atBot
      (𝓝 (∑ i, c i * ((m i).real K : ℂ))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ENNReal.continuousAt_toReal hc.measure_lt_top.ne).tendsto.comp (lim i))
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun U =>
    (h U.1 U.2.2.1 U.2.2.2).symm)

end Approximation

/-- No self-dual normalization of the Haar measure is needed. -/
private theorem surjective {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (μ : AdditiveHaarMeasure Y) : Function.Surjective (pairingFourierSB ψ hs hn μ) := by
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  let T := pairingFourierSB ψ hs hn μ
  obtain ⟨C, hC, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier μ.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn)
  have h2 (φ : SchwartzBruhat Y) (y : Y) : T (T φ) y = (C : ℂ) * φ (-y) := hi φ φ.2 y
  have h4 (φ : SchwartzBruhat Y) : T (T (T (T φ))) = ((C : ℂ) * C) • φ := by
    refine Subtype.ext (funext fun y => ?_)
    change T (T (T (T φ))) y = ((C : ℂ) * C) * φ y
    rw [h2, h2, neg_neg, mul_assoc]
  intro φ
  have h0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  refine ⟨((C : ℂ) * C)⁻¹ • T (T (T φ)), ?_⟩
  change T _ = φ
  rw [map_smul, h4, inv_smul_smul₀ (mul_ne_zero h0 h0)]

section Orbits

variable {Y : Type y} [TopologicalSpace Y] {G : Type g} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MulAction G Y] [ContinuousSMul G Y]

private theorem continuous_orbitMap (x : Y) : Continuous (orbitFunction G x id) := by
  apply (leftQuotient_isOpenQuotientMap (stabilizer G x)).isQuotientMap.continuous_iff.mpr
  exact continuous_inv.smul (continuous_const (y := x))

omit [TopologicalSpace Y] [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G Y] in
private theorem orbitMap_mem (x : Y) (q : LeftQuotient (stabilizer G x)) :
    orbitFunction G x id q ∈ orbit G x := by
  induction q using Quotient.inductionOn with
  | _ g => exact mem_orbit_iff.mpr ⟨g⁻¹, rfl⟩

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem mass (x : Y) [MeasurableSpace (LeftQuotient (stabilizer G x))]
    [OpensMeasurableSpace (LeftQuotient (stabilizer G x))]
    (ν : Measure (LeftQuotient (stabilizer G x))) {U : Set Y} (hc : IsCompact U)
    (ho : IsOpen U) :
    orbitalIntegral G x ν (Hecke.TestFunction.characteristic ⟨hc.isClosed, ho⟩ hc) =
      ((ν.map (orbitFunction G x id)).real U : ℂ) := by
  let p := orbitFunction G x id
  have hp : Measurable p := (continuous_orbitMap x).measurable
  have he : orbitFunction G x (Hecke.TestFunction.characteristic ⟨hc.isClosed, ho⟩ hc) =
      (p ⁻¹' U).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change U.indicator (fun _ => (1 : ℂ)) (g⁻¹ • x) = _
      by_cases h : g⁻¹ • x ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ p ⁻¹' U from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ p ⁻¹' U from h)]
  rw [orbitalIntegral, he, integral_indicator_const _ (hp ho.measurableSet),
    Complex.real_smul, mul_one, measureReal_def, measureReal_def,
    Measure.map_apply hp ho.measurableSet]

/-- Find a positive compact piece in the orbit itself, even when it is not closed. -/
private theorem positive_piece [SigmaCompactSpace G] (x : Y)
    [MeasurableSpace (LeftQuotient (stabilizer G x))]
    [OpensMeasurableSpace (LeftQuotient (stabilizer G x))]
    (ν : Measure (LeftQuotient (stabilizer G x))) (hν : ν ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ orbit G x ∧ (ν.map (orbitFunction G x id)) K ≠ 0 := by
  have ho : IsSigmaCompact (orbit G x) :=
    isSigmaCompact_range (continuous_id.smul (continuous_const (y := x)) :
      Continuous (fun g : G => g • x))
  obtain ⟨S, hc, hs⟩ := ho
  have hp : Measurable (orbitFunction G x id) := (continuous_orbitMap x).measurable
  by_contra! h
  have hz : ν (orbitFunction G x id ⁻¹' (⋃ n, S n)) = 0 := by
    rw [Set.preimage_iUnion]
    apply measure_iUnion_null
    intro n
    rw [← Measure.map_apply hp (hc n).measurableSet]
    exact h _ (hc n) (hs ▸ Set.subset_iUnion S n)
  have he : orbitFunction G x id ⁻¹' orbit G x = Set.univ :=
    Set.eq_univ_of_forall (fun q => orbitMap_mem x q)
  rw [hs, he] at hz
  exact hν (Measure.measure_univ_eq_zero.mp hz)

end Orbits
end OrbitalSeparation

open OrbitalSeparation

/-- Distinct orbits give independent Fourier transforms on the full test space. -/
theorem orbitalSeparation : OrbitalSeparationStatement.{f,y,g,o} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn μ G _ _ _ _ _ _ O _ x _ _ ν _ D hor hν hD
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := t2Space_of_finiteDimensional F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  let m (i : O) := (ν i).map (orbitFunction G (x i) id)
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  have htest (φ : SchwartzBruhat Y) : ∑ j, c j * D j φ = 0 := by
    obtain ⟨f, rfl⟩ := surjective ψ hs hn μ φ
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h f
  have hopen (U : Set Y) (hc : IsCompact U) (ho : IsOpen U) :
      ∑ j, c j * ((m j).real U : ℂ) = 0 := by
    have hU := htest (Hecke.TestFunction.characteristic ⟨hc.isClosed, ho⟩ hc)
    simp_rw [hD, mass _ _ hc ho] at hU
    exact hU
  obtain ⟨K, hc, hk, hpos⟩ := positive_piece (x i) (ν i) (hν i)
  have hsum := onCompact m c hopen hc
  classical
  rw [Finset.sum_eq_single i] at hsum
  · have hne : (m i).real K ≠ 0 := (ENNReal.toReal_pos hpos hc.measure_lt_top.ne).ne'
    exact (mul_eq_zero.mp hsum).resolve_right (Complex.ofReal_ne_zero.mpr hne)
  · intro j _ hji
    have hp := (continuous_orbitMap (G := G) (x j)).measurable
    have he : orbitFunction G (x j) id ⁻¹' K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hji (hor j i (orbit_eq_iff.mp
        ((orbit_eq_iff.mpr (orbitMap_mem (x j) q)).symm.trans (orbit_eq_iff.mpr (hk hq)))))
    simp [m, measureReal_def, Measure.map_apply hp hc.measurableSet, he]
  · simp

end Langlands.Endoscopy.Tempered
