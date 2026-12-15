import Langlands.Covering.KazhdanPatterson.KPTraceProductAverage
import Mathlib.MeasureTheory.Integral.Pi

/-! # Comparing Haar integrals by two-sided translation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open scoped Pointwise

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [MeasurableSpace Z] [BorelSpace Z]
  (μ : Measure Z) [μ.IsHaarMeasure] [SigmaFinite μ]

private theorem integral_left_average {T : Type*} [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    (ν : Measure T) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
    {j : T → Z} (hj : Continuous j) {F : Z → ℂ} (hF : Continuous F) (hK : HasCompactSupport F)
    {b : T → ℂ} (hb : Continuous b) (hbK : HasCompactSupport b) :
    (∫ z, ∫ t, b t * F ((j t)⁻¹ * z) ∂ν ∂μ) = (∫ t, b t ∂ν) * ∫ z, F z ∂μ := by
  let k (z : Z) (t : T) := b t * F ((j t)⁻¹ * z)
  have hi : Integrable (Function.uncurry k) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry k) := (hb.comp continuous_snd).mul
      (hF.comp ((hj.comp continuous_snd).inv.mul continuous_fst))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (((hbK.isCompact.image hj).mul hK.isCompact).prod hbK.isCompact)
    rintro ⟨z,t⟩ h
    by_contra hn
    obtain ⟨ht,hz⟩ := mul_ne_zero_iff.mp hn
    exact h ⟨⟨j t, ⟨t, subset_tsupport _ ht, rfl⟩, _, subset_tsupport _ hz,
      mul_inv_cancel_left _ _⟩, subset_tsupport _ ht⟩
  change (∫ z, ∫ t, k z t ∂ν ∂μ) = _
  rw [integral_integral_swap hi]
  simp only [k, integral_const_mul, integral_mul_left_eq_self, integral_mul_const]

variable [μ.IsMulRightInvariant]

private theorem integral_right_average {T : Type*} [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    (ν : Measure T) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
    {j : T → Z} (hj : Continuous j) {F : Z → ℂ} (hF : Continuous F) (hK : HasCompactSupport F)
    {b : T → ℂ} (hb : Continuous b) (hbK : HasCompactSupport b) :
    (∫ z, ∫ t, b t * F (z * (j t)⁻¹) ∂ν ∂μ) = (∫ t, b t ∂ν) * ∫ z, F z ∂μ := by
  let k (z : Z) (t : T) := b t * F (z * (j t)⁻¹)
  have hi : Integrable (Function.uncurry k) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry k) := (hb.comp continuous_snd).mul
      (hF.comp (continuous_fst.mul (hj.comp continuous_snd).inv))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((hK.isCompact.mul (hbK.isCompact.image hj)).prod hbK.isCompact)
    rintro ⟨z,t⟩ h
    by_contra hn
    obtain ⟨ht,hz⟩ := mul_ne_zero_iff.mp hn
    exact h ⟨⟨_, subset_tsupport _ hz, j t, ⟨t, subset_tsupport _ ht, rfl⟩,
      inv_mul_cancel_right _ _⟩, subset_tsupport _ ht⟩
  change (∫ z, ∫ t, k z t ∂ν ∂μ) = _
  rw [integral_integral_swap hi]
  simp only [k, integral_const_mul, integral_mul_right_eq_self, integral_mul_const]

variable {I : Type*} [Fintype I] {L : I → Type*} [∀ i, Group (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, T2Space (L i)] [∀ i, SecondCountableTopology (L i)]
  [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]
  (ν : ∀ i, Measure (L i)) [∀ i, (ν i).IsHaarMeasure] [∀ i, SigmaFinite (ν i)]

omit [∀ i, Group (L i)] [∀ i, SecondCountableTopology (L i)] [∀ i, BorelSpace (L i)]
  [∀ i, MeasurableSpace (L i)] in
private theorem compact_tensor {f : ∀ i, L i → ℂ} (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun t : ∀ i, L i => ∏ i, f i (t i)) := by
  apply HasCompactSupport.intro (isCompact_univ_pi (s := fun i => tsupport (f i))
    (fun i => (hf i).isCompact))
  intro t ht
  by_contra hn
  exact ht fun i _ => subset_tsupport (f i) (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ i) h))

/-- On translating the first function on the right and the second on the left,
they have the indicated local factors and share a residual scalar. -/
def kpTraceTwoSidedFactors (j : (∀ i, L i) → Z) (F B : Z → ℂ) (f b : ∀ i, L i → ℂ) : Prop :=
  ∀ z, ∃ (c : ℂ) (y : ∀ i, L i), ∀ t : ∀ i, L i,
    F (z * (j t)⁻¹) = c * ∏ i, f i (y i / t i) ∧
    B ((j t)⁻¹ * z) = c * ∏ i, b i ((t i)⁻¹ * y i)

variable [∀ i, IsTopologicalGroup (L i)] [∀ i, (ν i).IsInvInvariant]

/-- Normalizing with one reference integrand works for all products with these local factors. -/
theorem kpTraceTwoSidedFactors.integral {j : (∀ i, L i) → Z} (hj : Continuous j)
    {F B : Z → ℂ} (hF : Continuous F) (hFK : HasCompactSupport F)
    (hB : Continuous B) (hBK : HasCompactSupport B)
    {f b : ∀ i, L i → ℂ} (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (h : kpTraceTwoSidedFactors j F B f b) :
    (∏ i, ∫ x, b i x ∂ν i) * (∫ z, F z ∂μ) = (∏ i, ∫ x, f i x ∂ν i) * ∫ z, B z ∂μ := by
  have hc (g : ∀ i, L i → ℂ) (hg : ∀ i, Continuous (g i)) :
      Continuous (fun t : ∀ i, L i => ∏ i, g i (t i)) :=
    continuous_finsetProd _ fun i _ => (hg i).comp (continuous_apply i)
  rw [← integral_fintype_prod_eq_prod b, ← integral_fintype_prod_eq_prod f,
    ← integral_right_average μ (Measure.pi ν) hj hF hFK (hc b hb) (compact_tensor hbK),
    ← integral_left_average μ (Measure.pi ν) hj hB hBK (hc f hf) (compact_tensor hfK)]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro z
  obtain ⟨c,y,hy⟩ := h z
  simp only [fun t => (hy t).1, fun t => (hy t).2, mul_left_comm _ c, integral_const_mul,
    ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => b i x * f i (y i / x)),
    integral_fintype_prod_eq_prod (fun i x => f i x * b i (x⁻¹ * y i))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← integral_div_left_eq_self (fun x => f i x * b i (x⁻¹ * y i)) (ν i) (y i)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_mul_cancel_right, mul_comm]

open scoped Classical

private theorem finprod_split_tail {V : Type*} (S : Finset V) (a : V → ℂ)
    (ha : a.HasFiniteMulSupport) (g : V → ℂ) (hg : ∀ i ∉ S, g i = a i) :
    ∏ᶠ i, g i = (∏ᶠ i ∈ (S : Set V)ᶜ, a i) * ∏ i : S, g i := by
  have hs : ((S : Set V)ᶜ ∩ Function.mulSupport g).Finite := by
    apply ha.subset
    rintro i ⟨hi, h⟩
    exact fun he => h ((hg i hi).trans he)
  rw [← finprod_mem_univ g, ← compl_union_self (S : Set V),
    finprod_mem_union' disjoint_compl_left hs (S.finite_toSet.inter_of_left _),
    finprod_mem_coe_finset, Finset.prod_coe_sort]
  exact congrArg (· * _) (finprod_mem_congr rfl hg)

/-- Integrate two restricted products that agree outside a finite set. -/
theorem kpTraceTwoSidedFactors.integral_finprod {V : Type*} {A : V → Type*}
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, SecondCountableTopology (A i)] [∀ i, IsTopologicalGroup (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (m : ∀ i, Measure (A i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
    [∀ i, (m i).IsInvInvariant] (S : Finset V) {j : (∀ i : S, A i) → Z} (hj : Continuous j)
    {F B : Z → ℂ} (hF : Continuous F) (hFK : HasCompactSupport F)
    (hB : Continuous B) (hBK : HasCompactSupport B)
    {f b : ∀ i, A i → ℂ} (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (ht : ∀ i ∉ S, f i = b i)
    (h : ∀ z, ∃ y : ∀ i, A i, (fun i => b i (y i)).HasFiniteMulSupport ∧
      ∀ t : ∀ i : S, A i, let x := fun i => if hi : i ∈ S then y i / t ⟨i,hi⟩ else y i
        let u := fun i => if hi : i ∈ S then (t ⟨i,hi⟩)⁻¹ * y i else y i
        F (z * (j t)⁻¹) = ∏ᶠ i, f i (x i) ∧ B ((j t)⁻¹ * z) = ∏ᶠ i, b i (u i)) :
    (∏ i : S, ∫ x, b i x ∂m i) * (∫ z, F z ∂μ) =
      (∏ i : S, ∫ x, f i x ∂m i) * ∫ z, B z ∂μ := by
  have he : kpTraceTwoSidedFactors j F B (fun i : S => f i) (fun i : S => b i) := by
    intro z
    obtain ⟨y,hy,hy'⟩ := h z
    refine ⟨∏ᶠ i ∈ (S : Set V)ᶜ, b i (y i), fun i => y i, fun t => ?_⟩
    obtain ⟨hft,hbt⟩ := hy' t
    constructor
    · refine hft.trans ((finprod_split_tail S _ hy _ ?_).trans ?_)
      · intro i hi
        simp only [dite_eq_right hi, ht i hi]
      · simp only [dite_eq_left (Subtype.property _)]
    · refine hbt.trans ((finprod_split_tail S _ hy _ ?_).trans ?_)
      · intro i hi
        simp only [dite_eq_right hi]
      · simp only [dite_eq_left (Subtype.property _)]
  exact he.integral μ (fun i : S => m i) hj hF hFK hB hBK (fun i => hf i) (fun i => hfK i)
      (fun i => hb i) (fun i => hbK i)

end Langlands.KazhdanPatterson
