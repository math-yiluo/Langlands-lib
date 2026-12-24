import Langlands.Covering.KazhdanPatterson.KPTraceCentreNormalization
import Batteries.Tactic.OpenPrivate

/-! # Common reference integrals for two families of proper maps -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open Filter Function Set _root_.MeasureTheory
open scoped RestrictedProduct Classical
open private exists_reference_at from Langlands.Covering.KazhdanPatterson.KPTraceCentreNormalization

private theorem support_pullback {R A : Type} [TopologicalSpace R] [TopologicalSpace A] [T2Space A]
    {a : A → R} (ha : IsProperMap a) {f : R → ℝ} (hk : HasCompactSupport f) :
    HasCompactSupport (fun z => f (a z)) := by
  apply HasCompactSupport.intro (ha.isCompact_preimage hk.isCompact)
  exact fun z hz => Classical.byContradiction fun h => hz (subset_tsupport _ h)

private theorem normalize_reference_at {R A : Type} [TopologicalSpace R] [T2Space R]
    [LocallyCompactSpace R] [TopologicalSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (m : Measure A) [IsFiniteMeasureOnCompacts m] [Measure.IsOpenPosMeasure m]
    {a : A → R} (ha : IsProperMap a) (z : A) (U : Set R) :
    ∃ f : R → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ f (a z) ≠ 0 ∧
      (∫ y, f (a y) ∂m) = 1 ∧ (IsCompact U → IsOpen U → a z ∈ U → m (a ⁻¹' U) = 1 →
        (∀ x, f x = if x ∈ U then 1 else 0) ∧ tsupport f ⊆ U) := by
  obtain ⟨b,hb,hk,hn,hz,ht⟩ := exists_reference_at U (a z)
  let t := ∫ y, b (a y) ∂m
  have hp : 0 < t := (hb.comp ha.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (support_pullback ha hk) (fun y => hn (a y)) (x := z) hz
  refine ⟨fun x => t⁻¹ * b x, continuous_const.mul hb, ?_,
    fun x => mul_nonneg (inv_pos.mpr hp).le (hn x),mul_ne_zero (inv_ne_zero hp.ne') hz,?_,?_⟩
  · apply HasCompactSupport.intro hk.isCompact
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'
  · intro hc ho hu hm
    obtain ⟨he,hs⟩ := ht hc ho hu
    have h : (fun y => b (a y)) = (a ⁻¹' U).indicator (1 : A → ℝ) := by
      funext y
      by_cases hy : a y ∈ U <;> simp [he,hy]
    have ht' : t = 1 := by
      unfold t
      rw [h,integral_indicator_one (ho.preimage ha.continuous).measurableSet,
        Measure.real,hm,ENNReal.toReal_one]
    simpa only [ht',inv_one,one_mul] using (show (∀ x, b x = if x ∈ U then 1 else 0) ∧
      tsupport b ⊆ U from ⟨he,hs⟩)

section
variable {ι : Type} {R A : ι → Type} {U : ∀ i, Set (R i)} {Z : Type}
  [∀ i, TopologicalSpace (R i)] [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [TopologicalSpace Z] [MeasurableSpace Z]

/-- Normalized reference factors with global integral `c`. The product identity
is required on all coordinate lifts of each global point. -/
def kpTraceProjectedReference (U : ∀ i, Set (R i)) (a : ∀ i, A i → R i)
    (m : ∀ i, Measure (A i)) (p : Z → Πʳ i, [R i, U i]) (μ : Measure Z) (c : ℂ) : Prop :=
  ∃ (b : ∀ i, A i → ℂ) (B : Z → ℂ), (∀ i, Continuous (b i)) ∧ (∀ i, HasCompactSupport (b i)) ∧
    (∀ i, ∫ z, b i z ∂m i = 1) ∧ Continuous B ∧ HasCompactSupport B ∧
    (∫ z, B z ∂μ) = c ∧ (∀ z (y : ∀ i, A i), (∀ i, p z i = a i (y i)) → B z = ∏ᶠ i, b i (y i)) ∧
    (∀ᶠ i in cofinite, ∀ z, b i z = if a i z ∈ U i then 1 else 0)

private theorem mk_reference [∀ i, T2Space (R i)] [∀ i, T2Space (A i)] [T2Space Z]
    [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    {p : Z → Πʳ i, [R i, U i]} (hp : IsProperMap p) (z : Z)
    (m : ∀ i, Measure (A i)) {a : ∀ i, A i → R i} (ha : ∀ i, IsProperMap (a i))
    {f : ∀ i, R i → ℝ} (hf : ∀ i, Continuous (f i)) (hk : ∀ i, HasCompactSupport (f i))
    (hn : ∀ i x, 0 ≤ f i x) (hz : ∀ i, f i (p z i) ≠ 0)
    (h1 : ∀ i, ∫ y, f i (a i y) ∂m i = 1)
    (ht : ∀ᶠ i in cofinite, (∀ x, f i x = if x ∈ U i then 1 else 0) ∧ tsupport (f i) ⊆ U i) :
    let c := ((∫ y, kpTraceRestrictedTest U f (p y) ∂μ : ℝ) : ℂ)
    c ≠ 0 ∧ kpTraceProjectedReference U a m p μ c := by
  have hu := ht.mono fun i hi x hx => (hi.1 x).trans (ite_eq_left hx)
  obtain ⟨B,hB,hBK,hBn,hBe⟩ := kpTraceRestrictedTest.reference μ hp hf hk hu
    (ht.mono fun _ hi => hi.2) hn z hz
  have he : (∫ y, B y ∂μ) = ((∫ y, kpTraceRestrictedTest U f (p y) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hBe]
    exact (map_finprod Complex.ofRealHom (kpTraceRestrictedTest.finite hu (p y))).symm
  refine ⟨he.symm.trans_ne hBn,fun i y => (f i (a i y) : ℂ),B,
    fun i => Complex.continuous_ofReal.comp ((hf i).comp (ha i).continuous),?_,?_,hB,hBK,he,?_,?_⟩
  · intro i
    apply HasCompactSupport.intro (support_pullback (ha i) (hk i)).isCompact
    intro y hy
    rw [Complex.ofReal_eq_zero]
    exact Classical.byContradiction fun h => hy (subset_tsupport _ h)
  · intro i
    rw [integral_complex_ofReal,h1 i,Complex.ofReal_one]
  · intro y x hx
    rw [hBe]
    exact finprod_congr fun i => by rw [hx]
  · filter_upwards [ht] with i hi
    intro y
    simp only [hi.1,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
end

/-- Common projected integrals yield one nonzero product normalization on both sides. -/
def KPTracePairedReferenceStatement : Prop :=
  ∀ {ι : Type} {R A D : ι → Type} {U : ∀ i, Set (R i)} {Z W : Type}
    [∀ i, TopologicalSpace (R i)] [∀ i, T2Space (R i)] [∀ i, LocallyCompactSpace (R i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)] [∀ i, TopologicalSpace (D i)] [∀ i, T2Space (D i)]
    [∀ i, MeasurableSpace (D i)] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (ν : Measure W) [IsFiniteMeasureOnCompacts ν] [Measure.IsOpenPosMeasure ν]
    (m : ∀ i, Measure (A i)) [∀ i, IsFiniteMeasureOnCompacts (m i)] [∀ i, Measure.IsOpenPosMeasure (m i)]
    (n : ∀ i, Measure (D i)) {a : ∀ i, A i → R i} {d : ∀ i, D i → R i}
    {p : Z → Πʳ i, [R i, U i]} {q : W → Πʳ i, [R i, U i]} (x : ∀ i, A i) (z : Z) (w : W),
    (∀ i, IsProperMap (a i)) → (∀ i, IsProperMap (d i)) → IsProperMap p → IsProperMap q →
    (∀ i, p z i = a i (x i)) → (∀ i, q w i = a i (x i)) →
    (∀ᶠ i in cofinite, IsCompact (U i) ∧ IsOpen (U i) ∧ m i (a i ⁻¹' U i) = 1) →
    (∀ i (f : R i → ℝ), Continuous f → (∫ y, f (a i y) ∂m i) = ∫ y, f (d i y) ∂n i) →
    (∀ f : (Πʳ i, [R i, U i]) → ℝ, Continuous f → (∫ y, f (p y) ∂μ) = ∫ y, f (q y) ∂ν) →
    ∃ c : ℂ, c ≠ 0 ∧ kpTraceProjectedReference U a m p μ c ∧ kpTraceProjectedReference U d n q ν c

theorem kpTracePairedReference : KPTracePairedReferenceStatement := by
  intro ι R A D U Z W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ m _ _ n a d p q x z w
    ha hd hp hq hz hw hu hl hg
  choose f hf hk hn hx h1 ht using fun i => normalize_reference_at (m i) (ha i) (x i) (U i)
  have ht' := (hu.and (p z).eventually).mono fun i hi =>
    ht i hi.1.1 hi.1.2.1 (by rw [← hz]; exact hi.2) hi.1.2.2
  obtain ⟨hc,hm⟩ := mk_reference μ hp z m ha hf hk hn (fun i => by rw [hz]; exact hx i) h1 ht'
  obtain ⟨-,hν⟩ := mk_reference ν hq w n hd hf hk hn (fun i => by rw [hw]; exact hx i)
    (fun i => (hl i _ (hf i)).symm.trans (h1 i)) ht'
  refine ⟨_,hc,hm,?_⟩
  rw [hg _ (kpTraceRestrictedTest.continuous
    (ht'.mono fun i hi y hy => (hi.1 y).trans (ite_eq_left hy)) hf)]
  exact hν

end Langlands.KazhdanPatterson
