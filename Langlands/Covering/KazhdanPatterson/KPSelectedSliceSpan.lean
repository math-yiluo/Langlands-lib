import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceTensorExpansion
import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws

/-! # Local restrictions of a selected slice span -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open Function Filter
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v w

variable {ι : Type u} {G : ι → Type v} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type w} [CommGroup A] (D : RestrictedProductCocycleData K A)

local notation "E" q:max => (D.localCocycle q).Extension

/-- In a section with normalized tails, every slice of the selected factor is a local
restriction at a base point with identity coordinate at the slice place. This passes
to any submodule containing those restrictions. -/
def KPSelectedSliceSpanStatement : Prop :=
  ∀ (S : Finset ι) (q : S) (f : D.cocycle.Extension → ℂ) (φ : (∀ t : S, E t.val) → ℂ)
    (Φ : ∀ t, E t → ℂ),
    (∀ t ∉ S, Φ t 1 = 1) →
    (∀ z : D.RestrictedLocalCovers,
      f (D.coverMap z) = φ (fun t => z t.val) * ∏ᶠ t : {t // t ∉ S}, Φ t.val (z t.val)) →
    ∀ W : Submodule ℂ (E q.val → ℂ),
      (∀ z : D.RestrictedLocalCovers, z q.val = 1 →
        (fun x => f (D.localEmbedding q.val x * D.coverMap z)) ∈ W) →
      kpSelectedPlaceSliceSpan φ q ≤ W

theorem kpSelectedSliceSpan_le : KPSelectedSliceSpanStatement D := by
  intro S q f φ Φ hΦ hf W hW
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  let z : D.RestrictedLocalCovers :=
    ⟨fun t => if ht : t ∈ S then y ⟨t, ht⟩ else 1,
      S.finite_toSet.eventually_cofinite_notMem.mono fun t ht => by
        change t ∉ S at ht
        change (if ht : t ∈ S then y ⟨t, ht⟩ else 1) ∈ D.liftedLevel t
        rw [dite_eq_right ht]
        exact (D.liftedLevel t).one_mem⟩
  have hs : (fun x => φ (update y q x)) =
      fun x => f (D.localEmbedding q.val x * D.coverMap (D.replaceAt z q.val 1)) := by
    funext x
    rw [D.localEmbedding_mul_coverMap_replaceAt, mul_one, hf]
    have htuple : (fun t : S => D.replaceAt z q.val x t.val) = update y q x := by
      funext t
      by_cases ht : t = q
      · subst t
        rw [D.replaceAt_apply_self, update_self]
      · rw [D.replaceAt_apply_of_ne z (fun he => ht (Subtype.ext he)), update_of_ne ht]
        exact dite_eq_left t.property
    have htail (t : {t // t ∉ S}) : Φ t.val (D.replaceAt z q.val x t.val) = 1 := by
      have ht : t.val ≠ q.val := fun he => t.property (he ▸ q.property)
      rw [D.replaceAt_apply_of_ne z ht]
      exact (congrArg (Φ t.val) (dite_eq_right t.property)).trans (hΦ t.val t.property)
    rw [htuple, finprod_congr htail, finprod_one, mul_one]
  change (fun x => φ (update y q x)) ∈ W
  rw [hs]
  exact hW (D.replaceAt z q.val 1) (D.replaceAt_apply_self z q.val 1)

end Langlands.KazhdanPatterson
