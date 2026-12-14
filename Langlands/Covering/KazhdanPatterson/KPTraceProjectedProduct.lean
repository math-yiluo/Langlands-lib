import Langlands.Covering.KazhdanPatterson.KPTraceCentreFactorization
import Langlands.Covering.KazhdanPatterson.KPTraceCentreNormalization

/-! # Product tests supported over restricted products -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory _root_.Topology
open scoped RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H]
  {R : ι → Type*} {U : ∀ i, Set (R i)} [∀ i, TopologicalSpace (R i)]
  [∀ i, TopologicalSpace (G i)] [TopologicalSpace H]
  {q : (Πʳ i, [G i, K i]) →* H} {a : ∀ i, G i → R i}
  {p : H → Πʳ i, [R i, U i]}

/-- A pure product whose local supports project into the base levels at almost all places. -/
structure kpTraceProjectedProduct (q : (Πʳ i, [G i, K i]) →* H) (U : ∀ i, Set (R i))
    (a : ∀ i, G i → R i) (f : ∀ i, G i → ℂ) (k : H → ℂ) : Prop where
  continuous : ∀ i, Continuous (f i)
  compact : ∀ i, HasCompactSupport (f i)
  level : ∀ᶠ i in cofinite, ∀ g ∈ K i, f i g = 1
  projected : ∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → a i g ∈ U i
  product : ∀ x, k (q x) = ∏ᶠ i, f i (x i)

/-- Compactness follows by taking a box of projected supports downstairs. -/
theorem kpTraceProjectedProduct.global [T2Space H] [∀ i, T2Space (R i)]
    (hq : IsQuotientMap q) (hp : IsProperMap p) (ha : ∀ i, Continuous (a i))
    (he : ∀ x i, p (q x) i = a i (x i)) (hU : ∀ᶠ i in cofinite, IsCompact (U i))
    {f : ∀ i, G i → ℂ} {k : H → ℂ} (h : kpTraceProjectedProduct q U a f k) :
    Continuous k ∧ HasCompactSupport k := by
  have hk : k ∘ q = kpTraceRestrictedTest (fun i => (K i : Set (G i))) f := funext h.product
  refine ⟨hq.continuous_iff.mpr (hk.symm ▸ kpTraceRestrictedTest.continuous h.level h.continuous), ?_⟩
  let L := fun i => a i '' tsupport (f i)
  have hL (i : ι) : IsCompact (L i) := (h.compact i).isCompact.image (ha i)
  have hsub : ∀ᶠ i in cofinite, L i ⊆ U i := by
    filter_upwards [h.projected, hU] with i hi hUi
    exact Set.image_subset_iff.mpr (closure_minimal (fun x hx => hi x hx) (hUi.isClosed.preimage (ha i)))
  apply HasCompactSupport.intro (hp.isCompact_preimage (kpTraceRestrictedTest.compact_box L hL hsub))
  intro g hg
  obtain ⟨x,rfl⟩ := hq.surjective g
  by_contra hn
  rw [h.product] at hn
  apply hg
  intro i
  rw [he]
  exact ⟨x i, subset_tsupport _ (fun h0 => hn (finprod_eq_zero _ i h0
    (kpTraceRestrictedTest.finite h.level x))), rfl⟩

private theorem closed_centre {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] : IsClosed (Subgroup.center Y : Set Y) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer _

namespace kpTraceCentreCoordinates

local notation "Z" => fun i => Subgroup.center (G i)

variable (hc : ∀ x, q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i))
  {P M : Type*} [CommGroup P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] (e : H ≃ₜ* P × M)
  [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, MeasurableSpace (Subgroup.center (G i))] [∀ i, BorelSpace (Subgroup.center (G i))]
  [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H]
  [IsTopologicalGroup P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [IsTopologicalGroup M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace (Subgroup.center M)]
  [BorelSpace (Subgroup.center M)] [MeasurableSpace (Subgroup.center H)]
  [BorelSpace (Subgroup.center H)]
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]

set_option maxHeartbeats 800000 in
/-- One normalization of the local centres and one nonzero global scalar work for
every product with the indicated central transformation on the levels. -/
theorem exists_normalized_product [∀ i, T2Space (R i)] [∀ i, LocallyCompactSpace (R i)]
    (hq : IsQuotientMap q) (hp : IsProperMap p) (ha : ∀ i, IsProperMap (a i))
    (he : ∀ x i, p (q x) i = a i (x i)) (hU : ∀ᶠ i in cofinite, IsCompact (U i) ∧ IsOpen (U i)) :
    ∃ (m : ∀ i, Measure (Z i)) (c : ℂ), (∀ i, (m i).IsHaarMeasure) ∧ c ≠ 0 ∧
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ (f : ∀ i, G i → ℂ) (k : H → ℂ), kpTraceProjectedProduct q U a f k →
      (∀ᶠ i in cofinite, ∀ g ∈ K i, ∀ z : Z i,
        f i (z.val * g) * (restriction q hc e ω i z : ℂ) = if a i z.val ∈ U i then 1 else 0) →
      ∀ x, centerAverage ν ω (kpTraceSplitAverage e α k) (e (q x)).2 =
        (∏ᶠ i, centerAverage (m i) (restriction q hc e ω i) (f i) (x i)) * c := by
  let : ∀ i, LocallyCompactSpace (Z i) := fun i => (closed_centre (Y := G i)).locallyCompactSpace
  let : LocallyCompactSpace (Subgroup.center H) := (closed_centre (Y := H)).locallyCompactSpace
  let := kpTraceSplitCentreMeasure_haar e α ν
  have hp' : IsProperMap (fun z : Subgroup.center H => p z.val) :=
    hp.comp closed_centre.isClosedEmbedding_subtypeVal.isProperMap
  have ha' (i : ι) : IsProperMap (fun z : Z i => a i z.val) :=
    (ha i).comp closed_centre.isClosedEmbedding_subtypeVal.isProperMap
  have h1 (i : ι) : p 1 i = a i 1 := by simpa using he 1 i
  obtain ⟨m,b,B,hm,hb,hbK,hb1,hB,hBK,hBn,hBe,hbt⟩ :=
    kpTraceCentreNormalization (kpTraceSplitCentreMeasure e α ν) hp' ha' h1 hU
  refine ⟨m, _, hm, hBn, fun ω hω f k h ht x => ?_⟩
  obtain ⟨hk,hkK⟩ := h.global hq hp (fun i => (ha i).continuous) he (hU.mono fun _ hi => hi.1)
  refine split_product q hc e α ν m hq.continuous hq.surjective ω hω hb hbK hb1 hB hBK
    (fun y hy => hBe _ y (he _)) hk hkK h.continuous h.compact h.level h.product ?_ x
  filter_upwards [ht,hbt] with i hi hi'
  exact fun g hg z => (hi g hg z).trans (hi' z).symm

end kpTraceCentreCoordinates
end Langlands.KazhdanPatterson
