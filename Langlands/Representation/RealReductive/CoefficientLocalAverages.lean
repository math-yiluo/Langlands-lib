import Langlands.Analysis.LocalIntegralBound
import Langlands.Representation.RealReductive.CompactTranslateRelations
import Langlands.Representation.RealReductive.SmoothScalarCompactIntegral
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Local averages of centre-finite compact-bifinite functions -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Langlands.Analysis
open scoped ContDiff Manifold Topology

universe u v

namespace Langlands.RealReductive

section Conjugation

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem exists_conjugation_invariant_compact [LocallyCompactSpace H]
    (K : Subgroup H) (hK : IsCompact (K : Set H)) (U : Set H) (hU : U ∈ 𝓝 (1 : H)) :
    ∃ s ⊆ U, IsCompact s ∧ s ∈ 𝓝 (1 : H) ∧
      ∀ k ∈ K, ∀ x : H, k * x * k⁻¹ ∈ s ↔ x ∈ s := by
  obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.mp hU
  let j (p : H × H) := p.1 * p.2 * p.1⁻¹
  have hj : Continuous j := by unfold j; fun_prop
  have ht : (K : Set H) ×ˢ {(1 : H)} ⊆ j ⁻¹' O := by
    rintro ⟨k, x⟩ ⟨_, hx⟩
    change x = 1 at hx
    simpa [j, hx] using h1
  obtain ⟨A, B, _, hB, hA, hB1, hAB⟩ := generalized_tube_lemma hK isCompact_singleton
    (hO.preimage hj) ht
  obtain ⟨C, hC, hC1, hCB⟩ := exists_compact_subset hB (hB1 (mem_singleton _))
  let s := j '' ((K : Set H) ×ˢ C)
  have hs (k : H) (hk : k ∈ K) (x : H) (hx : x ∈ s) : k * x * k⁻¹ ∈ s := by
    obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ := hx
    exact ⟨(k * a, y), ⟨K.mul_mem hk ha, hy⟩, by simp [j, mul_assoc]⟩
  refine ⟨s, image_subset_iff.mpr (fun p hp => hOU (hAB (a := p) ⟨hA hp.1, hCB hp.2⟩)),
    (hK.prod hC).image hj, ?_, fun k hk x => ⟨fun hx => ?_, hs k hk x⟩⟩
  · apply Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hC1)
    exact fun x hx => ⟨(1, x), ⟨K.one_mem, hx⟩, by simp [j]⟩
  · simpa [mul_assoc] using hs k⁻¹ (K.inv_mem hk) _ hx

private theorem setIntegral_conjugation [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {s : Set H} (hs : MeasurableSet s) (k : H) (hk : ∀ x, k * x * k⁻¹ ∈ s ↔ x ∈ s)
    (f : H → ℂ) : (∫ x in s, f (k * x * k⁻¹) ∂μ) = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator hs]
  calc
    _ = ∫ x, s.indicator f (k * x * k⁻¹) ∂μ := by
      congr 1
      funext x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, indicator_of_mem ((hk x).mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hk x).mp hx)]
    _ = _ := (integral_mul_left_eq_self (μ := μ) (fun x => s.indicator f (x * k⁻¹)) k).trans
      (integral_mul_right_eq_self _ _)

end Conjugation

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

local instance averageNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance averageNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance averageExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance averageLieGroup : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "S" => R.smoothScalarFunctions
local notation "K" => R.maximalCompact
local notation "K₀" => R.maximalCompact.subgroupOf R.zeroGroup
local notation "D" => R.smoothScalarRightEnveloping
local notation "T" => R.smoothScalarBiTranslate
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- Multiplication on the specified side, with `true` for right translation. -/
def localTranslatePoint (right : Bool) (g x : G) : G := if right then g * x else x * g

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem contMDiff_localFamily (right : Bool) (w : S) :
    ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞
      (fun p : G × G => (w : G → ℂ) (localTranslatePoint right p.1 p.2)) := by
  cases right
  · exact w.property.comp ((contMDiff_mul I ∞).comp (contMDiff_snd.prodMk contMDiff_fst))
  · exact w.property.comp (contMDiff_mul I ∞)

private theorem exists_localAverage (hR : R.IsInnerType) (right : Bool)
    {s : Set R.zeroGroup} (hs : IsCompact s) :
    ∃ B : Module.End ℂ S,
      (∀ w : S, ∀ g, (B w : G → ℂ) g = ∫ x in s,
        (w : G → ℂ) (localTranslatePoint right g (x : G)) ∂μ) ∧
      ∀ w : S, ∀ z : R.envelopingCenter, D z.val w = 0 → D z.val (B w) = 0 := by
  let : T2Space G := R.t2Space
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let ν := Measure.comap (Subtype.val : s → R.zeroGroup) μ
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [comap_subtype_coe_apply hs.measurableSet, image_univ, Subtype.range_val]
    exact hs.measure_lt_top
  let j : C(s, G) := ⟨fun x => ((x : R.zeroGroup) : G), continuous_subtype_val.comp continuous_subtype_val⟩
  let φ (w : S) (p : G × G) := (w : G → ℂ) (localTranslatePoint right p.1 p.2)
  let A (w : S) := R.smoothScalarCompactIntegral ν 1 j (φ w) (contMDiff_localFamily right w)
  have he (w : S) (g : G) : (A w : G → ℂ) g = ∫ x in s,
      (w : G → ℂ) (localTranslatePoint right g (x : G)) ∂μ := by
    rw [← integral_subtype_comap hs.measurableSet]
    simp [A, RealReductiveGroup.smoothScalarCompactIntegral, φ, ν, j]
  have hi (w : S) (g : G) : IntegrableOn (fun x : R.zeroGroup =>
      (w : G → ℂ) (localTranslatePoint right g (x : G))) s μ := by
    refine ContinuousOn.integrableOn_compact (μ := μ) hs ?_
    apply Continuous.continuousOn
    exact w.property.continuous.comp (by cases right <;> simp [localTranslatePoint] <;> fun_prop)
  let B : Module.End ℂ S := {
    toFun := A
    map_add' := by
      intro w q
      apply Subtype.ext
      funext g
      change (A _ : G → ℂ) g = (A w : G → ℂ) g + (A q : G → ℂ) g
      rw [he, he, he, ← integral_add (hi w g) (hi q g)]
      rfl
    map_smul' := by
      intro c w
      apply Subtype.ext
      funext g
      change (A _ : G → ℂ) g = c • (A w : G → ℂ) g
      rw [he, he, ← integral_smul]
      rfl }
  refine ⟨B, he, fun w z hz => ?_⟩
  apply Subtype.ext
  funext g
  change (D z.val (A w) : G → ℂ) g = 0
  unfold A
  rw [R.smoothScalarCompactIntegral_enveloping ν 1 j]
  have hsec (x : s) : D z.val (R.smoothScalarFamilySection (φ w)
      (contMDiff_localFamily right w) (j x)) = 0 := by
    have ht : R.smoothScalarFamilySection (φ w) (contMDiff_localFamily right w) (j x) =
        T (if right then 1 else j x) (if right then j x else 1) w := by
      apply Subtype.ext
      funext g'
      cases right <;> simp [RealReductiveGroup.smoothScalarFamilySection, φ, localTranslatePoint]
    rw [ht, R.smoothCentralBitranslation hR, hz, map_zero]
  simp only [hsec, Submodule.coe_zero, Pi.zero_apply, smul_zero, integral_zero]

private theorem localAverage_commute (hR : R.IsInnerType) (right : Bool)
    {s : Set R.zeroGroup} (hs : IsCompact s)
    (hinv : ∀ k ∈ K₀, ∀ x : R.zeroGroup, k * x * k⁻¹ ∈ s ↔ x ∈ s)
    (B : Module.End ℂ S) (he : ∀ w : S, ∀ g, (B w : G → ℂ) g = ∫ x in s,
        (w : G → ℂ) (localTranslatePoint right g (x : G)) ∂μ)
    (a b : K) (w : S) : T (a : G) (b : G) (B w) = B (T (a : G) (b : G) w) := by
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.isMulRightInvariant_zeroGroup_haar hR μ
  apply Subtype.ext
  funext g
  rw [RealReductiveGroup.smoothScalarBiTranslate_apply, he, he]
  let k := if right then R.maximalCompactZeroGroupEquiv b else R.maximalCompactZeroGroupEquiv a⁻¹
  let φ (x : R.zeroGroup) := (w : G → ℂ) ((a : G) * localTranslatePoint right g (x : G) * (b : G))
  refine Eq.trans ?_ (setIntegral_conjugation μ hs.measurableSet k.val (hinv _ k.property) φ)
  congr 1
  funext x
  cases right <;> simp [φ, k, localTranslatePoint, mul_assoc]

/-- Uniform local integral bounds on either side over any compact neighborhood in the
zero group. The centre-finite and compact-bifinite hypotheses concern the full group. -/
theorem exists_coefficient_localIntegral_bound (hR : R.IsInnerType) (hP : P.IsMinimal)
    {f : G → ℂ} (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (right : Bool) {C : Set R.zeroGroup} (hC : IsCompact C) (h1 : C ∈ 𝓝 (1 : R.zeroGroup)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, ‖f g‖ ≤ B * ∫ x in C, ‖f (localTranslatePoint right g (x : G))‖ ∂μ := by
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := by
    obtain ⟨V, d, w, hw, hs, hd, hc⟩ := hz
    exact hw ▸ hs w
  let F : S := ⟨f, hf⟩
  obtain ⟨V, hV, hB⟩ := exists_finiteDimensional_compactRelationSpace hR hP F hz hK
  let L (g : G) (x : R.zeroGroup) := f (localTranslatePoint right g (x : G))
  have hL (g : G) : Continuous (L g) :=
    hf.continuous.comp (by cases right <;> simp [localTranslatePoint] <;> fun_prop)
  have hc : IsCompact (K₀ : Set R.zeroGroup) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
    exact isCompact_iff_compactSpace.mpr (R.maximalCompactZeroGroupEquiv.toHomeomorph.compactSpace)
  have hv (U : Set R.zeroGroup) (hU : U ∈ 𝓝 (1 : R.zeroGroup)) :
      ∃ s ⊆ U, IsCompact s ∧ s ∈ 𝓝 (1 : R.zeroGroup) ∧ (fun g => ∫ x in s, L g x ∂μ) ∈ V := by
    obtain ⟨s, hsU, hs, hs1, hinv⟩ := exists_conjugation_invariant_compact K₀ hc U hU
    obtain ⟨B, he, hd⟩ := exists_localAverage μ hR right hs
    refine ⟨s, hsU, hs, hs1, ?_⟩
    have heq : (B F : G → ℂ) = fun g => ∫ x in s, L g x ∂μ := funext (he F)
    exact heq ▸ hB B (localAverage_commute μ hR right hs hinv B he) (hd F)
  obtain ⟨B, hb, hi⟩ := exists_localIntegral_bound L hL _ V hv hC h1
  refine ⟨B, hb, fun g => ?_⟩
  have h0 : L g 1 = f g := by cases right <;> simp [L, localTranslatePoint]
  rw [← h0]
  exact hi g

end Langlands.RealReductive
