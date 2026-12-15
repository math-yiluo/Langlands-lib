import Langlands.Covering.KazhdanPatterson.KPContractingIntegral

/-! # Conjugacy into the Levi part of a contracting double coset -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Set Filter
open HarmonicAnalysis Hecke.TestFunction BaseChange Jacquet ContractingAverage
open HarmonicAnalysis.Distribution.RenardHecke
open private uniform_upper from Langlands.Covering.KazhdanPatterson.KPContractingIntegral

private theorem law_indicator {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsCompact (H : Set G)) (g : G) {S : Set G} (hS : IsClosed S) :
    law H hH (fun x => S.indicator (fun _ => (1 : ℂ)) (x*g)) {1} = 1 ↔
      ∀ m ∈ H, m*g ∈ S := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  let ν : Measure H := haarMeasure ⊤
  let f (x : H) := x.val*g
  have hf : Continuous f := continuous_subtype_val.mul continuous_const
  let b := S.indicator (fun _ => (1 : ℂ))
  have he : (b ∘ f) ⁻¹' {1} = f ⁻¹' S := by
    ext x
    by_cases hx : f x ∈ S <;> simp [b,hx]
  have hm : Measurable (b ∘ f) := by
    let : MeasurableSpace G := borel _
    have : BorelSpace G := ⟨rfl⟩
    exact (measurable_const.indicator hS.measurableSet).comp hf.measurable
  change ν.map (b ∘ f) {1} = 1 ↔ _
  rw [Measure.map_apply hm (measurableSet_singleton _),he,
    (hS.preimage hf).measure_eq_one_iff_eq_univ (μ := ν),eq_univ_iff_forall]
  exact ⟨fun h m hm => h ⟨m,hm⟩,fun h m => h m.val m.property⟩

/-- Every element of a contracting double coset is compactly conjugate to
a translate by a compact Levi element. -/
def KPContractingConjugacyStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G]
    (K : OpenSubgroup G) (_hK : IsCompact (K : Set G)) {N M O : Subgroup G},
    IsClosed (N : Set G) → IsClosed (M : Set G) →
    M ≤ Subgroup.normalizer N → M ≤ Subgroup.normalizer O →
    ∀ (g : G), IsIwahoriContraction K N M O g → (∀ m ∈ M, g*m = m*g) →
    (∀ L : OpenSubgroup G, ∃ J : OpenSubgroup G, J ≤ L ∧ IsIwahoriContraction J N M O g) →
    ∀ x ∈ doubleCosetSet K g, ∃ u ∈ K, ∃ m ∈ K.toSubgroup ⊓ M, x = u*(m*g)*u⁻¹

theorem kpContractingConjugacy : KPContractingConjugacyStatement := by
  intro G _ _ _ _ _ _ K hK N M O hN hM hMN hMO g hg hc hb
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let H := K.toSubgroup ⊓ M
  have hH : IsCompact (H : Set G) := hK.inter_right hM
  let S := (fun p : G × G => p.1 * (p.2*g) * p.1⁻¹) '' ((K : Set G) ×ˢ (H : Set G))
  have hS : IsClosed S := ((hK.prod hH).image (by fun_prop :
    Continuous (fun p : G × G => p.1 * (p.2*g) * p.1⁻¹))).isClosed
  have hstable (a : G) (ha : a ∈ K) (x : G) (hx : x ∈ S) : a*x*a⁻¹ ∈ S := by
    obtain ⟨⟨u,m⟩,⟨hu,hm⟩,rfl⟩ := hx
    refine ⟨(a*u,m),⟨K.mul_mem ha hu,hm⟩,?_⟩
    dsimp only
    group
  let Φ := S.indicator (fun _ => (1 : ℂ))
  have hi (a : G) (ha : a ∈ K) (x : G) : Φ (a*x*a⁻¹) = Φ x := by
    by_cases h : x ∈ S
    · unfold Φ
      rw [indicator_of_mem (hstable a ha x h),indicator_of_mem h]
    · have hn : a*x*a⁻¹ ∉ S := fun hy => h (by simpa [mul_assoc] using hstable _ (K.inv_mem ha) _ hy)
      unfold Φ
      rw [indicator_of_notMem hn,indicator_of_notMem h]
  have he := (contractingMeasure hK hM hMN hMO hg hc (uniform_upper hN hMN hK hb)
    (measurable_const.indicator hS.measurableSet) hi).1
  have hall : ∀ m ∈ K.toSubgroup, m*g ∈ S := by
    rw [← law_indicator K.toSubgroup hK g hS,he,law_indicator _ _ g hS]
    intro m hm
    exact ⟨(1,m),⟨K.one_mem,hm⟩,by simp⟩
  intro x hx
  obtain ⟨a,ha,b,hb',rfl⟩ := (mem_doubleCosetSet K g x).mp hx
  have h : a*g*b ∈ S := by
    have h' := hstable b⁻¹ (K.inv_mem hb') _ (hall (b*a) (K.mul_mem hb' ha))
    simpa [mul_assoc] using h'
  obtain ⟨⟨u,m⟩,⟨hu,hm⟩,heq⟩ := h
  exact ⟨u,hu,m,hm,heq.symm⟩

end Langlands.KazhdanPatterson
