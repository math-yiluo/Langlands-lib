import Langlands.Stabilization.Geometric.ParabolicConjugacyMeasure
import Langlands.Analysis.Local.CompactFactorizationRightModular

/-! # Invariance and null sets of parabolically induced measures -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Langlands.Aubert.General Topology
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

namespace ParabolicAverage

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P M U K : Subgroup G}

local instance subgroupBorel (H : Subgroup G) : BorelSpace H :=
  inferInstanceAs (BorelSpace (H : Set G))
local instance subgroupCountable (H : Subgroup G) : SecondCountableTopology H :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private theorem radical_change (h : IsSemidirectDecomposition P M U)
    [LocallyCompactSpace U] (du : Measure U) [du.IsHaarMeasure]
    (p : P) (m : M) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u : U, f ((p : G)⁻¹ * ((m : G) * (u : G)) * p) ∂du) =
      ((HaarModulus.restrictCharacter U P h.le_normalizer p : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ u : U, f (((h.projection p)⁻¹ * m * h.projection p : M) * (u : G)) ∂du := by
  let q : P := p⁻¹ * ⟨m, h.levi_le m.property⟩ * p
  let m' : M := (h.projection p)⁻¹ * m * h.projection p
  have he : h.projection q = m' := by
    unfold q
    rw [map_mul, map_mul, map_inv, h.projection_levi]
  let v : U := ⟨(m' : G)⁻¹ * (q : G), (h.projection_eq_iff q m').mp he⟩
  let e := HaarModulus.normalizerConj U (⟨p, h.le_normalizer p.property⟩)
  let em := e.toHomeomorph.toMeasurableEquiv
  let F : U → ℝ≥0∞ := fun u => f ((m' : G) * (u : G))
  have hF : Measurable F := hf.comp (measurable_const.mul measurable_subtype_coe)
  have eq (u : U) : f ((p : G)⁻¹ * ((m : G) * (u : G)) * p) = F (v * em.symm u) := by
    apply congrArg f
    change _ = (m' : G) * (((m' : G)⁻¹ * ((p : G)⁻¹ * (m : G) * p)) *
      ((p : G)⁻¹ * (u : G) * p))
    group
  simp_rw [eq]
  have hv : Measurable (fun u => F (v * u)) := hF.comp (measurable_const_mul v)
  rw [← lintegral_map hv em.symm.measurable, em.map_symm]
  change (∫⁻ u, F (v * u) ∂du.comap e) = _
  rw [← mulEquivHaarChar_smul_eq_comap du e, lintegral_smul_measure,
    lintegral_mul_left_eq_self F v, ENNReal.smul_def, smul_eq_mul]
  rw [HaarModulus.restrictCharacter_apply, HaarModulus.normalizerCharacter_apply]
  congr 3
  · exact BorelSpace.measurable_eq
  · apply proof_irrel_heq

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem modular_eq (h : IsSemidirectDecomposition P M U)
    [LocallyCompactSpace M] [LocallyCompactSpace U] [LocallyCompactSpace P]
    (hp : Continuous h.projection) (hM : ∀ m : M, modularCharacter m = 1)
    (hU : ∀ u : U, modularCharacter u = 1) (p : P) :
    modularCharacter p = (HaarModulus.restrictCharacter U P h.le_normalizer p : ℝ≥0) := by
  apply h.modularCharacter_eq_restrictCharacter_of_unimodular hp hM _ p
  intro u
  apply Units.ext
  rw [HaarModulus.normalizerCharacter_apply, Units.val_one, ← hU u, modularCharacter_eq_innerConjugation]
  congr 1

private theorem finite_on_compacts [LocallyCompactSpace M] [LocallyCompactSpace U]
    (h : IsSemidirectDecomposition P M U) (hp : Continuous h.projection)
    (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
    (ν : Measure M) [IsFiniteMeasureOnCompacts ν] (du : Measure U) [du.IsHaarMeasure]
    (dk : Measure K) [dk.IsHaarMeasure] : IsFiniteMeasureOnCompacts (parabolicMeasure ν du dk) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (parabolicOrbitMap (G := G) (M := M) (U := U) (K := K)) := by
    unfold parabolicOrbitMap
    fun_prop
  constructor
  intro C hC
  let D := (fun z : G × G => z.1 * z.2 * z.1⁻¹) '' ((K : Set G) ×ˢ C)
  have hd : IsCompact D := (hK.prod hC).image (by fun_prop)
  let b := P.subtype ∘ (h.coordinates hp)
  have hb : IsClosedEmbedding b := hP.isClosedEmbedding_subtypeVal.comp
    (h.coordinates hp).isClosedEmbedding
  have he := (hb.isCompact_preimage hd).prod (isCompact_univ (X := K))
  rw [parabolicMeasure, Measure.map_apply hf.measurable hC.measurableSet]
  refine lt_of_le_of_lt (measure_mono ?_) he.measure_lt_top
  rintro ⟨⟨m, u⟩, k⟩ hz
  refine ⟨⟨(k.val, _), ⟨k.property, hz⟩, ?_⟩, Set.mem_univ _⟩
  change (k : G) * ((k : G)⁻¹ * ((m : G) * (u : G)) * k) * (k : G)⁻¹ = (m : G) * (u : G)
  group

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem invariant_iff {S : Set G} (hs : ∀ a g : G, a ∈ S → g⁻¹ * a * g ∈ S)
    (a g : G) : g⁻¹ * a * g ∈ S ↔ a ∈ S := by
  refine ⟨fun ha => ?_, hs a g⟩
  simpa [mul_assoc] using hs _ g⁻¹ ha

private theorem ae_fibre (h : IsSemidirectDecomposition P M U) [LocallyCompactSpace U]
    (du : Measure U) [du.IsHaarMeasure] {S : Set G} (hS : MeasurableSet S)
    (hs : ∀ a g : G, a ∈ S → g⁻¹ * a * g ∈ S) {x m : M} (hm : IsConj x m) :
    (∀ᵐ u : U ∂du, (x : G) * u ∈ S) ↔ ∀ᵐ u : U ∂du, (m : G) * u ∈ S := by
  obtain ⟨b, hb⟩ := isConj_iff.mp hm
  let p : P := ⟨(b⁻¹ : M), h.levi_le (b⁻¹).property⟩
  let f := Sᶜ.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS.compl
  have hfc (a : G) : f ((p : G)⁻¹ * a * p) = f a := by
    have hv : ((p : G)⁻¹ * a * p ∈ Sᶜ) ↔ a ∈ Sᶜ := not_congr (invariant_iff hs a p)
    unfold f
    by_cases ha : a ∈ Sᶜ
    · rw [Set.indicator_of_mem (hv.mpr ha), Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem (mt hv.mp ha), Set.indicator_of_notMem ha]
  have hz (a : M) : (∀ᵐ u : U ∂du, (a : G) * u ∈ S) ↔
      (∫⁻ u : U, f ((a : G) * u) ∂du) = 0 := by
    let T := (fun u : U => (a : G) * u) ⁻¹' Sᶜ
    have ht : MeasurableSet T := (measurable_const.mul measurable_subtype_coe) hS.compl
    change du T = 0 ↔ ∫⁻ u, T.indicator (1 : U → ℝ≥0∞) u ∂du = 0
    rw [lintegral_indicator_one ht]
  have hchange := radical_change h du p x f hf
  have he : (h.projection p)⁻¹ * x * h.projection p = m := by
    rw [show h.projection p = b⁻¹ from h.projection_levi _, inv_inv, hb]
  simp_rw [hfc, he] at hchange
  rw [hz, hz, hchange, mul_eq_zero, or_iff_right (ENNReal.coe_ne_zero.mpr (Units.ne_zero _))]

private theorem compact_invariance [LocallyCompactSpace G]
    [LocallyCompactSpace M] [LocallyCompactSpace U]
    (h : IsSemidirectDecomposition P M U) (hp : Continuous h.projection)
    (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ p : P, ∃ k ∈ K, (p : G) * k = g)
    (hM : ∀ m : M, modularCharacter m = 1) (hU : ∀ u : U, modularCharacter u = 1)
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
    (ν : Measure M) [IsFiniteMeasureOnCompacts ν] (hν : ConjugacyInvariant ν)
    (hInt : ∀ f : G → ℝ≥0∞, Measurable f →
      (∫⁻ a, f a ∂parabolicMeasure ν du dk) = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ u : U,
        f ((k : G)⁻¹ * ((m : G) * (u : G)) * (k : G)) ∂du ∂ν ∂dk) :
    ConjugacyInvariant (parabolicMeasure ν du dk) := by
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  intro g
  apply Measure.ext_of_lintegral
  intro f hf
  let F : G → M → U → ℝ≥0∞ := fun a m u => f (a⁻¹ * ((m : G) * (u : G)) * a)
  let φ := fun a => ∫⁻ m, ∫⁻ u, F a m u ∂du ∂ν
  have hF : Measurable (fun z : (G × M) × U => F z.1.1 z.1.2 z.2) :=
    hf.comp (by fun_prop)
  have hφ : Measurable φ := hF.lintegral_prod_right'.lintegral_prod_right'
  have hcov (p : P) (a : G) : φ ((p : G) * a) = (modularCharacter p : ℝ≥0∞) * φ a := by
    let q := h.projection p
    let T := fun m => ∫⁻ u, F a m u ∂du
    have ht : Measurable T := hF.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id)
    have he (m : M) : (∫⁻ u, F ((p : G) * a) m u ∂du) =
        (modularCharacter p : ℝ≥0∞) * T (q⁻¹ * m * q) := by
      rw [modular_eq h hp hM hU p]
      simpa only [F, T, q, mul_inv_rev, mul_assoc] using
        radical_change h du p m (fun b => f (a⁻¹ * b * a)) (hf.comp (by fun_prop))
    have hq : Measurable (fun m => q⁻¹ * m * q) := by fun_prop
    unfold φ
    simp_rw [he]
    rw [lintegral_const_mul _ (f := fun m => T (q⁻¹ * m * q)) (ht.comp hq), ← lintegral_map ht hq, hν q]
  rw [lintegral_map hf (by fun_prop), hInt (fun a => f (g⁻¹ * a * g)) (hf.comp (by fun_prop)), hInt f hf]
  simpa only [φ, F, mul_inv_rev, mul_assoc] using
    CompactFactorization.lintegral_compact_mul_right_of_modular_hom P.subtype
      hP.isClosedEmbedding_subtypeVal K hK hPK dg dk φ hφ hcov g

theorem _root_.Langlands.Stabilization.Geometric.parabolicConjugacyMeasure : ParabolicConjugacyMeasureStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ P M U K _ _ h hp hP hK hPK hM hU dg _ _ du _ dk _ ν _ hν
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hmap : Measurable (parabolicOrbitMap (G := G) (M := M) (U := U) (K := K)) := by
    unfold parabolicOrbitMap
    fun_prop
  have hInt (f : G → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ a, f a ∂parabolicMeasure ν du dk) = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ u : U,
        f ((k : G)⁻¹ * ((m : G) * (u : G)) * (k : G)) ∂du ∂ν ∂dk := by
    have hj : Measurable (fun z : (M × U) × K => f (parabolicOrbitMap z)) := hf.comp hmap
    rw [parabolicMeasure, lintegral_map hf hmap, lintegral_prod_symm _ hj.aemeasurable]
    congr 1
    funext k
    exact lintegral_prod (fun z : M × U => f (parabolicOrbitMap (z, k)))
      (hj.comp (measurable_id.prodMk measurable_const)).aemeasurable
  refine ⟨finite_on_compacts h hp hP hK ν du dk,
    compact_invariance h hp hP hK hPK hM hU dg du dk ν hν hInt, hInt, ?_, ?_⟩
  · intro f hf
    have hi := hf.comp_measurable hmap
    rw [parabolicMeasure, integral_map hmap.aemeasurable hf.aestronglyMeasurable]
    exact (integral_prod _ hi).trans (integral_prod _ hi.integral_prod_left)
  · intro hne x hx S hS hs
    have hk (z : M × U) : (∀ᵐ k ∂dk, parabolicOrbitMap (z, k) ∈ S) ↔
        (z.1 : G) * z.2 ∈ S := by
      simp only [parabolicOrbitMap, invariant_iff hs, Filter.eventually_const]
    have hms : MeasurableSet {z : M × U | (z.1 : G) * z.2 ∈ S} :=
      (by fun_prop : Measurable (fun z : M × U => (z.1 : G) * z.2)) hS
    rw [parabolicMeasure, ae_map_iff (p := fun a => a ∈ S) hmap.aemeasurable hS,
      ae_prod_iff_ae_ae (p := fun z => parabolicOrbitMap z ∈ S) (hmap hS)]
    simp_rw [hk]
    rw [ae_prod_iff_ae_ae hms]
    constructor
    · intro hall
      have : (ae ν).NeBot := ae_neBot.mpr hne
      obtain ⟨m, hm, hu⟩ := (hx.and hall).exists
      exact (ae_fibre h du hS hs hm).mpr hu
    · intro hfull
      exact hx.mono fun m hm => (ae_fibre h du hS hs hm).mp hfull

end ParabolicAverage

end Langlands.Stabilization.Geometric
