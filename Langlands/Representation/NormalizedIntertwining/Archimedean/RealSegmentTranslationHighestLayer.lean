import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationFiltration
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalCoefficient

/-!
# The highest layer of the translation filtration

The largest height occurs at the repeated pair of largest exterior
and smallest dual exterior subsets. The top piece is the extremal line.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open private translationWeight_pairing
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor

variable {n p m : ℕ} (e : Fin n → ℤ)

theorem realSegmentTranslationHeight_sum (v : TranslationTensorIndex n p m) :
    realSegmentTranslationHeight e v =
      ∑ j, ((∑ i ∈ (v j).1.val, (e i : ℝ)) - ∑ i ∈ (v j).2.val, (e i : ℝ)) := by
  have h := translationWeight_pairing (fun j => (v j).1.val) (fun j => (v j).2.val)
    (fun i => (e i : ℂ))
  have hf := congrArg Complex.re h.symm
  simpa only [realSegmentTranslationHeight, translationWeightForm, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.re_sum, Complex.sub_re, Complex.intCast_re] using hf

theorem realSegmentTranslationHeight_intCast (v : TranslationTensorIndex n p m) :
    realSegmentTranslationHeight e v =
      (((∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i)) : ℤ) : ℝ) := by
  rw [realSegmentTranslationHeight_sum]
  push_cast
  rfl

private theorem sum_lt_sum_of_strict_separation {α : Type*} [DecidableEq α]
    (f : α → ℝ) (S T : Finset α) (hCard : T.card = S.card) (hDiff : T ≠ S)
    (hHigh : ∀ i ∈ S, ∀ j ∉ S, f j < f i) :
    ∑ i ∈ T, f i < ∑ i ∈ S, f i := by
  have hLow : (T \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hDiff (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h) hCard.ge)
  have hCard' := Finset.card_sdiff_comm hCard
  have hTop : (S \ T).Nonempty := Finset.card_pos.mp (hCard' ▸ Finset.card_pos.mpr hLow)
  obtain ⟨j, hj, hjMax⟩ := Finset.exists_max_image (T \ S) f hLow
  have hlt : ∑ i ∈ T \ S, f i < ∑ i ∈ S \ T, f i := by
    calc
      ∑ i ∈ T \ S, f i ≤ ∑ _ ∈ T \ S, f j := Finset.sum_le_sum hjMax
      _ = ∑ _ ∈ S \ T, f j := by rw [Finset.sum_const, Finset.sum_const, hCard']
      _ < ∑ i ∈ S \ T, f i :=
        Finset.sum_lt_sum_of_nonempty hTop fun i hi =>
          hHigh i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2
  rw [← Finset.sum_inter_add_sum_sdiff T S, ← Finset.sum_inter_add_sum_sdiff S T,
    Finset.inter_comm T S]
  linarith

private theorem height_maximum_strict (S T : TranslationSubset n p)
    (hHigh : ∀ i ∈ S.val, ∀ j ∉ S.val, e j < e i)
    (hLow : ∀ i ∈ T.val, ∀ j ∉ T.val, e i < e j)
    (v : TranslationTensorIndex n p m) (hv : v ≠ fun _ => (S, T)) :
    realSegmentTranslationHeight e v <
      realSegmentTranslationHeight e (fun _ : Fin m => (S, T)) := by
  let f (i : Fin n) : ℝ := e i
  have hS (U : TranslationSubset n p) (h : U ≠ S) : ∑ i ∈ U.val, f i < ∑ i ∈ S.val, f i :=
    sum_lt_sum_of_strict_separation f S.val U.val (U.prop.trans S.prop.symm)
      (fun he => h (Subtype.ext he)) fun i hi j hj => by
        change (e j : ℝ) < (e i : ℝ)
        exact_mod_cast hHigh i hi j hj
  have hT (U : TranslationSubset n p) (h : U ≠ T) : ∑ i ∈ T.val, f i < ∑ i ∈ U.val, f i := by
    have h' := sum_lt_sum_of_strict_separation (-f) T.val U.val (U.prop.trans T.prop.symm)
      (fun he => h (Subtype.ext he)) fun i hi j hj => by
        change -f j < -f i
        apply neg_lt_neg
        change (e i : ℝ) < (e j : ℝ)
        exact_mod_cast hLow i hi j hj
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_lt_neg_iff] at h'
    exact h'
  have hS' (U : TranslationSubset n p) : ∑ i ∈ U.val, f i ≤ ∑ i ∈ S.val, f i := by
    by_cases h : U = S
    · rw [h]
    · exact (hS U h).le
  have hT' (U : TranslationSubset n p) : ∑ i ∈ T.val, f i ≤ ∑ i ∈ U.val, f i := by
    by_cases h : U = T
    · rw [h]
    · exact (hT U h).le
  rw [realSegmentTranslationHeight_sum, realSegmentTranslationHeight_sum]
  apply Finset.sum_lt_sum (fun j _ => sub_le_sub (hS' (v j).1) (hT' (v j).2))
  have hne : ∃ j, v j ≠ (S, T) := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, Finset.mem_univ _, ?_⟩
  change (∑ i ∈ (v j).1.val, f i) - (∑ i ∈ (v j).2.val, f i) <
    (∑ i ∈ S.val, f i) - (∑ i ∈ T.val, f i)
  by_cases hs : (v j).1 = S
  · have ht : (v j).2 ≠ T := fun ht => hj (Prod.ext hs ht)
    linarith [hS' (v j).1, hT (v j).2 ht]
  · linarith [hS (v j).1 hs, hT' (v j).2]

/-- The top layer of the height filtration is the extremal coefficient line
when the two subsets are separated from their complements by the grades. -/
def RealSegmentTranslationHighestLayerStatement (S T : TranslationSubset n p) : Prop :=
  (∀ i ∈ S.val, ∀ j ∉ S.val, e j < e i) →
  (∀ i ∈ T.val, ∀ j ∉ T.val, e i < e j) →
  realSegmentTranslationHeightAtLeast e
    (realSegmentTranslationHeight e (fun _ : Fin m => (S, T))) =
    realSegmentExtremalSubspace (m := m) S T

theorem realSegmentTranslationHighestLayer (S T : TranslationSubset n p) :
    RealSegmentTranslationHighestLayerStatement (m := m) e S T := by
  classical
  intro hHigh hLow
  let v₀ : TranslationTensorIndex n p m := fun _ => (S, T)
  let x₀ := translationExtremalVector m S T
  have hCoord (v : TranslationTensorIndex n p m) : x₀ v = if v = v₀ then 1 else 0 := by
    simp [x₀, v₀, translationExtremalVector, translationCoordinates, Finsupp.single_apply, eq_comm]
  apply le_antisymm
  · intro x hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x v₀, ?_⟩
    change (x v₀) • x₀ = x
    funext v
    change x v₀ * x₀ v = x v
    by_cases h : v = v₀
    · subst v
      rw [hCoord, ite_eq_left rfl, mul_one]
    · rw [hCoord, ite_eq_right h, mul_zero]
      exact (hx v (height_maximum_strict e S T hHigh hLow v h)).symm
  · intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    intro v hv
    change c * x₀ v = 0
    have h : v ≠ v₀ := fun h => by subst v; exact (lt_irrefl _ hv)
    rw [hCoord, ite_eq_right h, mul_zero]

#check RealSegmentTranslationHighestLayerStatement

end Langlands.NormalizedIntertwining.Archimedean
