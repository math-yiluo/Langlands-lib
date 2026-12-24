import Langlands.Covering.KazhdanPatterson.KPTracePairedReference
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor

/-! # Factoring a normalized tensor with prescribed central measures -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter _root_.Topology kpTraceCentreCoordinates
open scoped Classical RestrictedProduct

/-- A normalized reference fixes the scalar in the tensor identity and the
local averages at the identity away from a finite set. -/
def KPTraceReferenceTensorStatement : Prop :=
    ∀ {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
    {K : ∀ i, Subgroup (G i)} {H : Type} [Group H]
    (q : (Πʳ i, [G i, K i]) →* H)
    (hc : ∀ x, q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i))
    {P M : Type} [TopologicalSpace H] [CommGroup P] [TopologicalSpace P]
    [Group M] [TopologicalSpace M] (e : H ≃ₜ* P × M)
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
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
    (m : ∀ i, Measure (Subgroup.center (G i))) [∀ i, (m i).IsHaarMeasure]
    {R : ι → Type} {U : ∀ i, Set (R i)} [∀ i, TopologicalSpace (R i)]
    {a : ∀ i, Subgroup.center (G i) → R i} {p : Subgroup.center H → Πʳ i, [R i, U i]} {c : ℂ},
    c ≠ 0 → kpTraceProjectedReference U a m p (kpTraceSplitCentreMeasure e α ν) c →
    IsQuotientMap q → (∀ (y : ∀ i, Subgroup.center (G i))
      (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i) i, p (lift q hc y hy) i = a i (y i)) →
    ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
    ∀ {k : H → ℂ}, Continuous k → HasCompactSupport k →
    ∀ {f : ∀ i, G i → ℂ}, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
    (∀ᶠ i in cofinite, ∀ g ∈ K i, f i g = 1) → (∀ x, k (q x) = ∏ᶠ i, f i (x i)) →
    (∀ᶠ i in cofinite, ∀ g ∈ K i, ∀ z : Subgroup.center (G i),
      f i (z.val * g) * (restriction q hc e ω i z : ℂ) = if a i z ∈ U i then 1 else 0) →
    (∀ᶠ i in cofinite, centerAverage (m i) (restriction q hc e ω i) (f i) 1 = 1) ∧
    ∀ x : Πʳ i, [G i, K i], centerAverage ν ω (kpTraceNormalizedSplit e α c k) (e (q x)).2 =
      ∏ᶠ i, centerAverage (m i) (restriction q hc e ω i) (f i) (x i)

theorem kpTraceReferenceTensor : KPTraceReferenceTensorStatement := by
  intro ι G _ K H _ q hc P M _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    α _ _ ν _ m _ R U _ a p c hn h hq he ω hω k hk hkK f hf hfK hf1 hke ht
  obtain ⟨b,B,hb,hbK,hb1,hB,hBK,hc',hBe,hbt⟩ := h
  have ht' : ∀ᶠ i in cofinite, ∀ g ∈ K i, ∀ z : Subgroup.center (G i),
      f i (z.val * g) * (restriction q hc e ω i z : ℂ) = b i z := by
    filter_upwards [ht,hbt] with i hi hi'
    exact fun g hg z => (hi g hg z).trans (hi' z).symm
  constructor
  · filter_upwards [ht'] with i hi
    exact (integral_congr_ae (Eventually.of_forall (hi 1 (K i).one_mem))).trans (hb1 i)
  · intro x
    apply kpTraceNormalizedSplit_average e α ν ω hn
    rw [← hc']
    exact split_product q hc e α ν m hq.continuous hq.surjective ω hω hb hbK hb1 hB hBK
      (fun y hy => hBe _ y (he y hy)) hk hkK hf hfK hf1 hke ht' x

namespace kpTraceCentreCoordinates
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type} [Group H] [TopologicalSpace H]
  (q : (Πʳ i, [G i, K i]) ≃ₜ* H)

local notation "Z" => fun i => Subgroup.center (G i)
variable {P M : Type} [CommGroup P] [TopologicalSpace P]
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

local notation "χₗ" => restriction q.toMonoidHom (linear_centre q) e

/-- The linear normalization uses a power map in the reference factors. -/
theorem kpTrace_linear_reference_tensor (j : ℕ) (m : ∀ i, Measure (Z i)) [∀ i, (m i).IsHaarMeasure]
    {c : ℂ} (hc : c ≠ 0)
    (h : kpTraceProjectedReference (fun i => (K i : Set (G i))) (fun _ z => z.val ^ j) m
      (fun z : Subgroup.center H => q.symm (z.val ^ j)) (kpTraceSplitCentreMeasure e α ν) c)
    (hu : ∀ᶠ i in cofinite, ∀ z : Z i, z.val ^ j ∈ K i ↔ z.val ∈ K i)
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ f : ∀ i, G i → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
      (∀ᶠ i in cofinite, ∀ g, f i g = if g ∈ K i then 1 else 0) →
      Continuous (linearTensor q f) ∧ HasCompactSupport (linearTensor q f) ∧
      (∀ᶠ i in cofinite, centerAverage (m i) (χₗ ω i) (f i) 1 = 1) ∧
      ∀ x : Πʳ i, [G i, K i],
        centerAverage ν ω (kpTraceNormalizedSplit e α c (linearTensor q f)) (e (q x)).2 =
          ∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i) := by
  have hq : IsQuotientMap q.toMonoidHom := q.toHomeomorph.isQuotientMap
  have hp : IsProperMap q.symm := q.symm.toHomeomorph.isProperMap
  have he (x : Πʳ i, [G i, K i]) (i : ι) : q.symm (q.toMonoidHom x) i = id (x i) := by
    change q.symm (q x) i = x i
    rw [q.symm_apply_apply]
  intro ω hω f hf hfK ht
  have hprod : kpTraceProjectedProduct q.toMonoidHom (fun i => (K i : Set (G i)))
      (fun i => (id : G i → G i)) f (linearTensor q f) := by
    refine ⟨hf,hfK,?_,?_,linearTensor_apply q f⟩
    · exact ht.mono fun i hi g hg => (hi g).trans (ite_eq_left hg)
    · exact ht.mono fun i hi g hg => by
        by_contra hn
        exact hg ((hi g).trans (ite_eq_right hn))
  obtain ⟨hcont,hcomp⟩ := hprod.global hq hp (fun _ => continuous_id) he (hK.mono fun _ hi => hi.1)
  refine ⟨hcont,hcomp,kpTraceReferenceTensor _ (linear_centre q) e α ν m hc h hq ?_
    ω hω hcont hcomp hf hfK hprod.level hprod.product ?_⟩
  · intro y hy i
    let x : Πʳ i, [G i, K i] := ⟨fun i => (y i).val,hy⟩
    change q.symm ((q x) ^ j) i = (y i).val ^ j
    rw [map_pow,q.symm_apply_apply]
    rfl
  let ψ := ω.comp (kpTraceCentreSnd e)
  have hψ : Continuous ψ := hω.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)
  filter_upwards [ht, hu, single_tail q.toMonoidHom (linear_centre q) hq.continuous ψ hψ] with i hi hiu hi'
  intro g hg z
  change f i (z.val * g) * (ψ (single q.toMonoidHom (linear_centre q) i z) : ℂ) =
    if z.val ^ j ∈ K i then 1 else 0
  simp only [hiu z,hi]
  by_cases hz : z.val ∈ K i
  · rw [ite_eq_left hz, ite_eq_left ((K i).mul_mem hz hg), hi' _ hz, Units.val_one, one_mul]
  · have hm' : z.val * g ∉ K i := fun hzg => hz (by simpa using (K i).mul_mem hzg ((K i).inv_mem hg))
    rw [ite_eq_right hz, ite_eq_right hm', zero_mul]

end kpTraceCentreCoordinates
namespace RestrictedProductCocycleData
open private proper_projection from Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor
open kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
variable {ι : Type} [Nonempty ι] {G : ι → Type} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type} [CommGroup A] (D : RestrictedProductCocycleData K A)

local notation "E" => D.cocycle.Extension
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "Z" => fun i => Subgroup.center (L i)
variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable [Finite A] [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, T2Space (D.localCocycle i).Extension]
  [∀ i, SecondCountableTopology (D.localCocycle i).Extension]
  [∀ i, LocallyCompactSpace (D.localCocycle i).Extension]
  [∀ i, MeasurableSpace (Subgroup.center (D.localCocycle i).Extension)]
  [∀ i, BorelSpace (Subgroup.center (D.localCocycle i).Extension)]
  [T2Space D.cocycle.Extension] [SecondCountableTopology D.cocycle.Extension]
  [LocallyCompactSpace D.cocycle.Extension]
  [MeasurableSpace (Subgroup.center D.cocycle.Extension)] [BorelSpace (Subgroup.center D.cocycle.Extension)]
  {P M : Type} [CommGroup P] [TopologicalSpace P] [IsTopologicalGroup P]
  [SecondCountableTopology P] [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
  (e : D.cocycle.Extension ≃ₜ* P × M)
  (α : Measure P) [α.IsHaarMeasure] [α.IsMulRightInvariant]
  (ν : Measure (Subgroup.center M)) [ν.IsHaarMeasure]

local notation "χₗ" => restriction D.coverMap D.coverMap_mem_center_iff e

include hOpen in
/-- The covering normalization uses projection in the reference factors. -/
theorem kpTrace_cover_reference_tensor (m : ∀ i, Measure (Z i)) [∀ i, (m i).IsHaarMeasure]
    {c : ℂ} (hc : c ≠ 0)
    (h : kpTraceProjectedReference (fun i => (K i : Set (G i)))
      (fun i z => projection (D.localCocycle i) z.val) m
      (fun z : Subgroup.center E => projection D.cocycle z.val) (kpTraceSplitCentreMeasure e α ν) c)
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hK : ∀ᶠ i in cofinite, IsCompact (K i : Set (G i)) ∧ IsOpen (K i : Set (G i))) :
      ∀ (ω : Subgroup.center M →* ℂˣ), Continuous ω →
      ∀ (χ : A →* ℂˣ), (∀ a, χ a * ω (kpTraceCentreSnd e (D.kpTraceCoefficient a)) = 1) →
      ∀ f : ∀ i, L i → ℂ, D.IsGenuineLocalFactors χ f → (∀ i, Continuous (f i)) →
      (∀ i, HasCompactSupport (f i)) → (∀ᶠ i in cofinite, ∀ g, f i g ≠ 0 → g.right ∈ K i) →
      Continuous (D.restrictedTensor f) ∧ HasCompactSupport (D.restrictedTensor f) ∧
      (∀ᶠ i in cofinite, centerAverage (m i) (χₗ ω i) (f i) 1 = 1) ∧
      ∀ x : D.RestrictedLocalCovers,
        centerAverage ν ω (kpTraceNormalizedSplit e α c (D.restrictedTensor f)) (e (D.coverMap x)).2 =
          ∏ᶠ i, centerAverage (m i) (χₗ ω i) (f i) (x i) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hq := (D.coverMap_isOpenQuotientMap hOpen).isQuotientMap
  have hp := proper_projection D.cocycle (D.adelicProjection_isLocalHomeomorph hOpen hπ)
  have he (x : D.RestrictedLocalCovers) (i : ι) :
      projection D.cocycle (D.coverMap x) i = projection (D.localCocycle i) (x i) := rfl
  intro ω hω χ hχ f hf hf' hfK ht
  have hprod : kpTraceProjectedProduct D.coverMap (fun i => (K i : Set (G i)))
      (fun i => projection (D.localCocycle i)) f (D.restrictedTensor f) :=
    ⟨hf',hfK,hf.eventually_eq_one,ht,hf.restrictedTensor_coverMap⟩
  obtain ⟨hcont,hcomp⟩ := hprod.global hq hp (fun i => (hπ i).continuous) he (hK.mono fun _ hi => hi.1)
  refine ⟨hcont,hcomp,kpTraceReferenceTensor _ D.coverMap_mem_center_iff e α ν m hc h hq
    (fun y hy i => rfl) ω hω hcont hcomp hf' hfK hprod.level hprod.product ?_⟩
  exact D.kpTrace_tensor_tail hOpen (ω.comp (kpTraceCentreSnd e))
    (hω.comp ((e.continuous.comp continuous_subtype_val).snd.subtype_mk _)) hχ hf ht

end RestrictedProductCocycleData
end Langlands.KazhdanPatterson
