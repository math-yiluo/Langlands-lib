import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Lindelof

/-! # Integration of sums over finite fibres -/

noncomputable section

open Set MeasureTheory Function
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {X Y E : Type*} [NormedAddCommGroup E]

/-- Sum a function over the fibre of `p` in a specified subset of the source.
In the integration formula the fibres in that subset are finite. -/
def restrictedFiberSum (p : X → Y) (S : Set X) (F : X → E) (y : Y) : E :=
  ∑' x : {x : S // p x = y}, F x.1

/-- Reindex a finite fibre sum using any finite set of representatives. -/
theorem restrictedFiberSum_eq_sum (p : X → Y) (S : Set X) (F : X → E)
    (y : Y) {I : Type*} [Fintype I] (e : I ≃ {x : S // p x = y}) :
    restrictedFiberSum p S F y = ∑ i, F (e i).1 := by
  rw [restrictedFiberSum, ← e.tsum_eq]
  exact tsum_fintype _

private theorem restrictedFiberSum_eq_tsum_extend (p : X → Y) (S : Set X)
    (V : ℕ → Set X) (hsub : ∀ i, V i ⊆ S) (hcover : ⋃ i, V i = S)
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (hinj : ∀ i, InjOn p (V i))
    (F : X → E) (y : Y) :
    restrictedFiberSum p S F y =
      ∑' i, extend (fun x : V i => p x) (fun x => F x) 0 y := by
  classical
  let I : Set ℕ := {i | y ∈ p '' V i}
  have hmem (x : S) : ∃ i, (x : X) ∈ V i := mem_iUnion.mp (hcover ▸ x.2)
  let toIndex (x : {x : S // p x = y}) : I :=
    ⟨(hmem x.1).choose, x.1, (hmem x.1).choose_spec, x.2⟩
  have hindex (x : {x : S // p x = y}) : (x.1 : X) ∈ V (toIndex x) := (hmem x.1).choose_spec
  have heb : Bijective toIndex := by
    constructor
    · intro x z hxz
      have hi : (toIndex x : ℕ) = toIndex z := congrArg Subtype.val hxz
      exact Subtype.ext (Subtype.ext (hinj _ (hindex x) (hi.symm ▸ hindex z) (x.2.trans z.2.symm)))
    · intro i
      obtain ⟨x, hx, rfl⟩ := i.2
      let z : {z : S // p z = p x} := ⟨⟨x, hsub _ hx⟩, rfl⟩
      exact ⟨z, Subtype.ext (by
        by_contra hn
        exact (disjoint_left.mp (hd hn)) (hindex z) hx)⟩
  let e := Equiv.ofBijective toIndex heb
  let g (i : ℕ) := extend (fun x : V i => p x) (fun x => F x) 0 y
  have hge (x : {x : S // p x = y}) : g (e x) = F x.1 := by
    change g (toIndex x) = _
    exact (congrArg (extend (fun z : V (toIndex x) => p z) (fun z => F z) 0) x.2.symm).trans
      (Injective.extend_apply (fun a b hab => Subtype.ext (hinj _ a.2 b.2 hab))
        _ _ (⟨x.1, hindex x⟩ : V (toIndex x)))
  calc
    restrictedFiberSum p S F y = ∑' x : {x : S // p x = y}, g (e x) := by
      simp only [restrictedFiberSum, hge]
    _ = ∑' i : I, g i := e.tsum_eq (fun i : I => g i)
    _ = ∑' i, g i := by
      rw [tsum_subtype I g]
      apply tsum_congr
      intro i
      by_cases hi : i ∈ I
      · exact indicator_of_mem hi g
      · rw [indicator_of_notMem hi, ← show g i = 0 from
          extend_apply' _ _ _ (fun ⟨a, ha⟩ => hi ⟨a, a.2, ha⟩)]

variable [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- When a measurable map locally transports the source measure to the target measure
on each branch image, integrating the sum over the fibres integrates the original
function over the specified subset of the source. -/
theorem integrable_restrictedFiberSum_of_locally (p : X → Y) (hp : Measurable p)
    (μ : Measure X) (ν : Measure Y) {S : Set X} (hS : MeasurableSet S)
    (hlocal : ∀ x ∈ S, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      MeasurableEmbedding (fun z : U => p z) ∧ (μ.restrict U).map p = ν.restrict (p '' U))
    (F : X → E) (hF : Measurable F) (hFi : IntegrableOn F S μ) :
    Integrable (restrictedFiberSum p S F) ν ∧
      ∫ y, restrictedFiberSum p S F y ∂ν = ∫ x in S, F x ∂μ := by
  classical
  rcases eq_empty_or_nonempty S with rfl | hSne
  · have hz : restrictedFiberSum p (∅ : Set X) F = 0 := by
      funext y
      simp [restrictedFiberSum]
    simp [hz]
  let : Nonempty S := hSne.to_subtype
  choose U hmem ho he hm using fun x : S => hlocal x x.2
  obtain ⟨a, ha⟩ := eq_open_union_nat U ho
  let U' (i : ℕ) := U (a i)
  let V (i : ℕ) := disjointed U' i ∩ S
  have hU' i : MeasurableSet (U' i) := (ho (a i)).measurableSet
  have hV i : MeasurableSet (V i) := (MeasurableSet.disjointed hU' i).inter hS
  have hsub i : V i ⊆ U' i := inter_subset_left.trans (disjointed_subset U' i)
  have hd : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    exact (disjoint_disjointed U' hij).mono inter_subset_left inter_subset_left
  have hcover : ⋃ i, V i = S := by
    simp only [V, ← iUnion_inter, iUnion_disjointed, U', ha]
    exact inter_eq_right.mpr fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  have he' i : MeasurableEmbedding (fun x : V i => p x) :=
    (he (a i)).comp
      ⟨inclusion_injective (hsub i), measurable_inclusion (hsub i),
        fun _ hs => (hV i).image_inclusion (hsub i) hs⟩
  have himg (i : ℕ) : MeasurableSet (p '' V i) := by
    rw [← Subtype.range_coe (s := V i), ← range_comp]
    exact (he' i).measurableSet_range
  have hmap (i : ℕ) : (μ.restrict (V i)).map p = ν.restrict (p '' V i) := by
    have hpre : p ⁻¹' (p '' V i) ∩ U' i = V i := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, heq⟩, hx⟩
        have hzx : (⟨z, hsub i hz⟩ : U' i) = ⟨x, hx⟩ := (he (a i)).injective heq
        have heq' : z = x := congrArg Subtype.val hzx
        exact heq' ▸ hz
      · intro hx
        exact ⟨⟨x, hx, rfl⟩, hsub i hx⟩
    rw [← Measure.restrict_restrict_of_subset (image_mono (hsub i)), ← hm (a i),
      Measure.restrict_map hp (himg i), Measure.restrict_restrict (hp (himg i)), hpre]
  have hμ : Measure.sum (fun i => μ.restrict (V i)) = μ.restrict S := by
    rw [← Measure.restrict_iUnion hd hV, hcover]
  let g (i : ℕ) := extend (fun x : V i => p x) (fun x => F x) 0
  have hg (i : ℕ) : Measurable (g i) :=
    (he' i).measurable_extend (hF.comp measurable_subtype_coe) measurable_const
  have hg₀ (i : ℕ) (y : Y) (hy : y ∉ p '' V i) : g i y = 0 :=
    extend_apply' _ _ _ (fun ⟨x, hx⟩ => hy ⟨x, x.2, hx⟩)
  have hg_comp (i : ℕ) : g i ∘ p =ᵐ[μ.restrict (V i)] F :=
    (ae_restrict_mem (hV i)).mono fun x hx =>
      (he' i).injective.extend_apply (fun z : V i => F z) (0 : Y → E) ⟨x, hx⟩
  have hg_ind (i : ℕ) : (p '' V i).indicator (g i) = g i :=
    indicator_eq_self.mpr fun y hy => by
      by_contra hn
      exact hy (hg₀ i y hn)
  have h_int (i : ℕ) : ∫ y, g i y ∂ν = ∫ x in V i, F x ∂μ := by
    rw [← hg_ind i, integral_indicator (himg i), ← hmap i,
      integral_map hp.aemeasurable (hg i).aestronglyMeasurable]
    exact integral_congr_ae (hg_comp i)
  have h_norm (i : ℕ) : ∫⁻ y, ‖g i y‖ₑ ∂ν = ∫⁻ x in V i, ‖F x‖ₑ ∂μ := by
    have hind : (p '' V i).indicator (fun y => ‖g i y‖ₑ) = fun y => ‖g i y‖ₑ :=
      indicator_eq_self.mpr fun y hy => by
        by_contra hn
        exact hy (by simp only [hg₀ i y hn, enorm_zero])
    rw [← hind, lintegral_indicator (himg i), ← hmap i, lintegral_map (hg i).enorm hp]
    exact lintegral_congr_ae ((hg_comp i).mono fun _ heq => congrArg enorm heq)
  have hseries : (∑' i, ∫⁻ y, ‖g i y‖ₑ ∂ν) = ∫⁻ x in S, ‖F x‖ₑ ∂μ := by
    simp only [h_norm, ← lintegral_sum_measure, hμ]
  have hsum : restrictedFiberSum p S F = fun y => ∑' i, g i y := by
    funext y
    exact restrictedFiberSum_eq_tsum_extend p S V (fun _ => inter_subset_right) hcover hd
      (fun i x hx z hz heq => congrArg Subtype.val
        ((he' i).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨z, hz⟩) heq)) F y
  rw [hsum]
  refine ⟨⟨(Measurable.tsum hg).aestronglyMeasurable, ?_⟩, ?_⟩
  · calc
      (∫⁻ y, ‖∑' i, g i y‖ₑ ∂ν) ≤ ∫⁻ y, ∑' i, ‖g i y‖ₑ ∂ν :=
        lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∑' i, ∫⁻ y, ‖g i y‖ₑ ∂ν := lintegral_tsum fun i => (hg i).enorm.aemeasurable
      _ < ∞ := hseries ▸ hFi.2
  · rw [integral_tsum (fun i => (hg i).aestronglyMeasurable) (hseries.trans_ne hFi.2.ne)]
    simp_rw [h_int]
    rw [← integral_sum_measure, hμ]
    rwa [hμ]

end Langlands.Analysis
