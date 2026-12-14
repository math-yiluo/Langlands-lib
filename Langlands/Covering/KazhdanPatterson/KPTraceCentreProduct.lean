import Langlands.Covering.KazhdanPatterson.KPTraceProductAverage
import Mathlib.MeasureTheory.Integral.Pi

/-! # Comparing central integrals by finite sets of local translations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open scoped Pointwise

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [MeasurableSpace Z] [BorelSpace Z]
  (μ : Measure Z) [μ.IsHaarMeasure] [SigmaFinite μ]

private theorem integral_translated_average {T : Type*} [TopologicalSpace T] [T2Space T]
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

variable {I : Type*} [Fintype I] {L : I → Type*} [∀ i, CommGroup (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, T2Space (L i)] [∀ i, SecondCountableTopology (L i)]
  [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]
  (ν : ∀ i, Measure (L i)) [∀ i, (ν i).IsHaarMeasure] [∀ i, SigmaFinite (ν i)]

omit [∀ i, CommGroup (L i)] [∀ i, SecondCountableTopology (L i)] [∀ i, BorelSpace (L i)]
  [∀ i, MeasurableSpace (L i)] in
private theorem compact_tensor {f : ∀ i, L i → ℂ} (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun t : ∀ i, L i => ∏ i, f i (t i)) := by
  apply HasCompactSupport.intro (isCompact_univ_pi (s := fun i => tsupport (f i))
    (fun i => (hf i).isCompact))
  intro t ht
  by_contra hn
  exact ht fun i _ => subset_tsupport (f i) (fun h => hn (Finset.prod_eq_zero (Finset.mem_univ i) h))

/-- The two integrands, translated at the given places, have the same residual factor
and the same shift of the local variables. The shift need not be uniquely determined. -/
def kpTraceCentreFactors (j : (∀ i, L i) → Z) (F B : Z → ℂ) (f b : ∀ i, L i → ℂ) : Prop :=
  ∀ z, ∃ (c : ℂ) (y : ∀ i, L i), ∀ t : ∀ i, L i,
    F ((j t)⁻¹ * z) = c * ∏ i, f i (y i / t i) ∧
    B ((j t)⁻¹ * z) = c * ∏ i, b i (y i / t i)

variable [∀ i, IsTopologicalGroup (L i)] [∀ i, (ν i).IsInvInvariant]

/-- Normalizing with one reference integrand works for all products with these local factors. -/
theorem kpTraceCentreFactors.integral {j : (∀ i, L i) → Z} (hj : Continuous j)
    {F B : Z → ℂ} (hF : Continuous F) (hFK : HasCompactSupport F)
    (hB : Continuous B) (hBK : HasCompactSupport B)
    {f b : ∀ i, L i → ℂ} (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (h : kpTraceCentreFactors j F B f b) :
    (∏ i, ∫ x, b i x ∂ν i) * (∫ z, F z ∂μ) = (∏ i, ∫ x, f i x ∂ν i) * ∫ z, B z ∂μ := by
  have hc (g : ∀ i, L i → ℂ) (hg : ∀ i, Continuous (g i)) :
      Continuous (fun t : ∀ i, L i => ∏ i, g i (t i)) :=
    continuous_finsetProd _ fun i _ => (hg i).comp (continuous_apply i)
  rw [← integral_fintype_prod_eq_prod b, ← integral_fintype_prod_eq_prod f,
    ← integral_translated_average μ (Measure.pi ν) hj hF hFK (hc b hb) (compact_tensor hbK),
    ← integral_translated_average μ (Measure.pi ν) hj hB hBK (hc f hf) (compact_tensor hfK)]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro z
  obtain ⟨c,y,hy⟩ := h z
  simp only [fun t => (hy t).1, fun t => (hy t).2, mul_left_comm _ c, integral_const_mul,
    ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => b i x * f i (y i / x)),
    integral_fintype_prod_eq_prod (fun i x => f i x * b i (y i / x))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← integral_div_left_eq_self (fun x => f i x * b i (y i / x)) (ν i) (y i)]
  simp only [div_div_cancel, mul_comm]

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

/-- A reference product with each local integral one determines the constant for all
restricted products agreeing with it outside the selected finite set. -/
theorem kpTraceCentreFactors.integral_finprod {V : Type*} {A : V → Type*}
    [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, SecondCountableTopology (A i)] [∀ i, IsTopologicalGroup (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (m : ∀ i, Measure (A i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
    [∀ i, (m i).IsInvInvariant] (S : Finset V) {j : (∀ i : S, A i) → Z} (hj : Continuous j)
    {F B : Z → ℂ} (hF : Continuous F) (hFK : HasCompactSupport F)
    (hB : Continuous B) (hBK : HasCompactSupport B)
    {f b : ∀ i, A i → ℂ} (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (hb : ∀ i, Continuous (b i)) (hbK : ∀ i, HasCompactSupport (b i))
    (h1 : ∀ i, ∫ x, b i x ∂m i = 1) (ht : ∀ i ∉ S, f i = b i)
    (h : ∀ z, ∃ y : ∀ i, A i, (fun i => b i (y i)).HasFiniteMulSupport ∧
      ∀ t : ∀ i : S, A i, let x := fun i => if hi : i ∈ S then y i / t ⟨i,hi⟩ else y i
        F ((j t)⁻¹ * z) = ∏ᶠ i, f i (x i) ∧ B ((j t)⁻¹ * z) = ∏ᶠ i, b i (x i)) :
    (∫ z, F z ∂μ) = (∏ᶠ i, ∫ x, f i x ∂m i) * ∫ z, B z ∂μ := by
  have he : kpTraceCentreFactors j F B (fun i : S => f i) (fun i : S => b i) := by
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
  have hs : Function.mulSupport (fun i => ∫ x, f i x ∂m i) ⊆ S := by
    intro i hi
    by_contra hn
    exact hi (by dsimp only; rw [ht i hn, h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, ← Finset.prod_coe_sort]
  simpa only [h1, Finset.prod_const_one, one_mul] using
    he.integral μ (fun i : S => m i) hj hF hFK hB hBK (fun i => hf i) (fun i => hfK i)
      (fun i => hb i) (fun i => hbK i)

end Langlands.KazhdanPatterson
