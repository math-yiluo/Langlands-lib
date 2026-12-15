import Langlands.Covering.KazhdanPatterson.KPContractingAverage
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Regular

/-! # Measurable class functions on contracting cosets -/

noncomputable section
namespace Langlands.KazhdanPatterson.ContractingAverage

open MeasureTheory MeasureTheory.Measure Set Filter
open HarmonicAnalysis.Distribution.RenardHecke
open scoped _root_.Topology Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private theorem le_of_tests [LocallyCompactSpace G] {μ ν : Measure G}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : G → ℂ, IsLocallyConstant f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν)
    (U : Set G) (ho : IsOpen U) : μ U ≤ ν U := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hc => ?_
  obtain ⟨V,W,_,hw,hv,hw',hs⟩ := generalized_tube_lemma hc (isCompact_singleton (x := (1:G)))
    (ho.preimage (continuous_fst.mul continuous_snd)) (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change y = 1 at hy
      simpa [hy] using hC hx)
  obtain ⟨L,hL⟩ := NonarchimedeanGroup.is_nonarchimedean W (hw.mem_nhds (hw' rfl))
  let A := C * (L : Set G)
  have h₁ : C ⊆ A := fun x hx => ⟨x,hx,1,L.one_mem,mul_one x⟩
  have h₂ : A ⊆ U := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hs (a := (x,y)) ⟨hv hx,hL hy⟩
  have ha : IsOpen A := L.isOpen.mul_left
  have hb : IsClosed A := L.isClosed.mul_left_of_isCompact hc
  have hl : IsLocallyConstant (A.indicator (fun _ => (1:ℂ))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ A
    · filter_upwards [ha.mem_nhds hx] with y hy using by simp [hx,hy]
    · filter_upwards [hb.isOpen_compl.mem_nhds hx] with y hy using by simp [hx,show y ∉ A from hy]
  have e := h _ hl
  simp only [integral_indicator ha.measurableSet,setIntegral_const,Complex.real_smul,mul_one,
    Complex.ofReal_inj,Measure.real] at e
  exact (measure_mono h₁).trans ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A)
    (measure_ne_top ν A) |>.mp e).le.trans (measure_mono h₂))

private def orb (K H : Subgroup G) (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (g : G) : Measure G :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  letI : MeasurableSpace K := borel K
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace K := ⟨rfl⟩
  haveI : BorelSpace H := ⟨rfl⟩
  ((haarMeasure ⊤ : Measure H).prod (haarMeasure ⊤ : Measure K)).map
    (fun p => p.2.val * (p.1.val * g) * p.2.val⁻¹)

/-- Distribution of the values of an ambient function on a compact subgroup. -/
def law (H : Subgroup G) (hH : IsCompact (H : Set G)) (f : G → ℂ) : Measure ℂ :=
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  (haarMeasure ⊤ : Measure H).map (fun x => f x.val)

omit [T2Space G] [SecondCountableTopology G] in
theorem avg_eq_integral_law (H : Subgroup G) (hH : IsCompact (H : Set G))
    {f : G → ℂ} (hf : Measurable f) : avg H hH f = ∫ z, z ∂law H hH f := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hm : Measurable (fun x : H => f x.val) := hf.comp continuous_subtype_val.measurable
  exact (integral_map (μ := haarMeasure ⊤) hm.aemeasurable measurable_id.aestronglyMeasurable).symm

omit [T2Space G] in
private theorem orb_spec (K H : Subgroup G) (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (g : G) : IsFiniteMeasure (orb K H hK hH g) ∧
    (∀ f : G → ℂ, IsLocallyConstant f →
      (∫ x, f x ∂orb K H hK hH g) = avg H hH (fun x => avg K hK (fun y => f (y*(x*g)*y⁻¹)))) ∧
    (∀ f : G → ℂ, Measurable f → (∀ y ∈ K, ∀ x, f (y*x*y⁻¹) = f x) →
      (orb K H hK hH g).map f = law H hH (fun x => f (x*g))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace K := borel K
  let : MeasurableSpace H := borel H
  have : BorelSpace K := ⟨rfl⟩
  have : BorelSpace H := ⟨rfl⟩
  have : SecondCountableTopology K := TopologicalSpace.secondCountableTopology_induced _ G Subtype.val
  have := isProbabilityMeasure_haarMeasure_top (H := K)
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  let μ : Measure H := haarMeasure ⊤
  let ν : Measure K := haarMeasure ⊤
  let a (p : H × K) := p.2.val * (p.1.val * g) * p.2.val⁻¹
  have ha : Continuous a := by unfold a; fun_prop
  change IsFiniteMeasure ((μ.prod ν).map a) ∧ _
  refine ⟨inferInstance,?_,?_⟩
  · intro f hf
    rw [show orb K H hK hH g = (μ.prod ν).map a from rfl,
      integral_map ha.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
    exact integral_prod _ ((hf.continuous.comp ha).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · intro f hf hi
    rw [show orb K H hK hH g = (μ.prod ν).map a from rfl, Measure.map_map hf ha.measurable]
    let b (x : H) := f (x.val*g)
    have hb : Measurable b := hf.comp (continuous_subtype_val.mul continuous_const).measurable
    have e : f ∘ a = b ∘ Prod.fst := funext fun p => hi _ p.2.property _
    rw [e,← Measure.map_map hb measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem class_avg (K : Subgroup G) (hK : IsCompact (K : Set G))
    {f : G → ℂ} (hf : IsLocallyConstant f) :
    let F (x : G) := avg K hK (fun y => f (y*x*y⁻¹))
    IsLocallyConstant F ∧ ∀ k ∈ K, ∀ x, F (k*x*k⁻¹) = F x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := K)
  have := isMulRightInvariant_of_compact (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K))
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have he : ∀ᶠ z in 𝓝 x, ∀ k ∈ K, f (k*z*k⁻¹) = f (k*x*k⁻¹) := by
      apply hK.eventually_forall_of_forall_eventually
      intro k _
      have ha : Continuous (fun p : G × G => p.2*p.1*p.2⁻¹) := by fun_prop
      have hb : Continuous (fun p : G × G => p.2*x*p.2⁻¹) := by fun_prop
      filter_upwards [(hf.comp_continuous ha).eventually_eq (x,k),
        (hf.comp_continuous hb).eventually_eq (x,k)] with p h h' using h.trans h'.symm
    filter_upwards [he] with z hz
    unfold avg
    exact integral_congr_ae (Eventually.of_forall (fun k => hz k k.property))
  · intro k hk x
    refine Eq.trans ?_ (integral_mul_right_eq_self (μ := haarMeasure ⊤)
      (fun y : K => f (y.val*x*y.val⁻¹)) ⟨k,hk⟩)
    unfold avg
    apply integral_congr_ae
    filter_upwards with y
    change f (y.val*(k*x*k⁻¹)*y.val⁻¹) = f (y.val*k*x*(y.val*k)⁻¹)
    congr 1
    group

/-- Equality for locally constant class functions determines the law of every
measurable class function for the same conjugating subgroup. -/
theorem law_eq_of_tests [LocallyCompactSpace G] {K H : Subgroup G}
    (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G)) (g : G)
    (he : ∀ f : G → ℂ, IsLocallyConstant f → (∀ k ∈ K, ∀ x, f (k*x*k⁻¹) = f x) →
      avg K hK (fun x => f (x*g)) = avg H hH (fun x => f (x*g)))
    {f : G → ℂ} (hf : Measurable f) (hi : ∀ k ∈ K, ∀ x, f (k*x*k⁻¹) = f x) :
    law K hK (fun x => f (x*g)) = law H hH (fun x => f (x*g)) := by
  obtain ⟨h₁,e₁,l₁⟩ := orb_spec K K hK hK g
  obtain ⟨h₂,e₂,l₂⟩ := orb_spec K H hK hH g
  have e (φ : G → ℂ) (hφ : IsLocallyConstant φ) :
      (∫ x, φ x ∂orb K K hK hK g) = ∫ x, φ x ∂orb K H hK hH g := by
    rw [e₁ φ hφ,e₂ φ hφ]
    exact he _ (class_avg K hK hφ).1 (class_avg K hK hφ).2
  rw [← l₁ f hf hi,← l₂ f hf hi]
  exact congrArg (fun ν : Measure G => ν.map f) (OuterRegular.ext_isOpen fun U ho =>
    le_antisymm (le_of_tests e U ho) (le_of_tests (fun φ hφ => (e φ hφ).symm) U ho))

open Jacquet

/-- The two compact translates give the same distribution of values of any
measurable function invariant under conjugation by the open subgroup. -/
def ContractingMeasureStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {K : OpenSubgroup G} {N M O : Subgroup G}
    (hK : IsCompact (K : Set G)) (hM : IsClosed (M : Set G)),
    M ≤ Subgroup.normalizer N → M ≤ Subgroup.normalizer O →
    ∀ {g : G}, IsIwahoriContraction K N M O g → (∀ m ∈ M, g*m = m*g) →
    (∀ L : OpenSubgroup G, ∃ s : ℕ, ∀ u ∈ K.toSubgroup ⊓ N, g^s*u*(g^s)⁻¹ ∈ L) →
    ∀ {Φ : G → ℂ}, Measurable Φ → (∀ k ∈ K, ∀ x : G, Φ (k*x*k⁻¹) = Φ x) →
    law K.toSubgroup hK (fun x => Φ (x*g)) =
      law (K.toSubgroup ⊓ M) (hK.inter_right hM) (fun x => Φ (x*g)) ∧
    avg K.toSubgroup hK (fun x => Φ (x*g)) =
      avg (K.toSubgroup ⊓ M) (hK.inter_right hM) (fun x => Φ (x*g))

theorem contractingMeasure : ContractingMeasureStatement := by
  intro G _ _ _ _ _ _ _ _ K N M O hK hM hMN hMO g hg hc hu Φ hl hi
  have e := law_eq_of_tests (K := K.toSubgroup) (H := K.toSubgroup ⊓ M) hK (hK.inter_right hM) g
    (fun _ h i => avg_eq_levi hK hM hMN hMO hg hc hu h i) hl hi
  have hm : Measurable (fun x => Φ (x*g)) := hl.comp (continuous_id.mul continuous_const).measurable
  exact ⟨e, by rw [avg_eq_integral_law _ _ hm,avg_eq_integral_law _ _ hm,e]⟩

end Langlands.KazhdanPatterson.ContractingAverage
