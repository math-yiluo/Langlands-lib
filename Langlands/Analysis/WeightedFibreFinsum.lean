import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Complex.BigOperators

/-!
# Weighted finite sums over fibres

Nonnegative fibre entries let finiteness of the support of the weighted
fibre totals control the support of the individual weighted entries.
-/

open Function
open scoped BigOperators

namespace Langlands.Analysis

/-- A finite sum of weighted nonnegative fibre totals can be expanded into
the sum of the individual weighted entries, which also has finite support. -/
abbrev WeightedFibreFinsumStatement {T S : Type*} (π : T → S) (w : S → ℂ)
    (b : T → ℝ) : Prop :=
  (∀ t, 0 ≤ b t) →
  (∀ a, HasFiniteSupport (fun t : {t : T // π t = a} => b t.val)) →
  HasFiniteSupport (fun a => w a * Complex.ofReal (∑ᶠ t : {t : T // π t = a}, b t.val)) →
  HasFiniteSupport (fun t => w (π t) * (b t : ℂ)) ∧
    (∑ᶠ t, w (π t) * (b t : ℂ)) =
      ∑ᶠ a, w a * Complex.ofReal (∑ᶠ t : {t : T // π t = a}, b t.val)

theorem weightedFibreFinsum {T S : Type*} (π : T → S) (w : S → ℂ)
    (b : T → ℝ) : WeightedFibreFinsumStatement π w b := by
  classical
  intro hb hfinite hweighted
  let term : T → ℂ := fun t => w (π t) * (b t : ℂ)
  let total : S → ℂ := fun a => w a * Complex.ofReal (∑ᶠ t : {t : T // π t = a}, b t.val)
  change (support total).Finite at hweighted
  change (support term).Finite ∧ finsum term = finsum total
  have himage : π '' support term ⊆ support total := by
    rintro a ⟨t, ht, rfl⟩
    have hw : w (π t) ≠ 0 := by
      intro hz
      exact ht (by simp [term, hz])
    have hbt : b t ≠ 0 := by
      intro hz
      exact ht (by simp [term, hz])
    have hpos : 0 < ∑ᶠ u : {u : T // π u = π t}, b u.val :=
      finsum_pos (fun u => hb u.val) ⟨⟨t, rfl⟩, lt_of_le_of_ne (hb t) (Ne.symm hbt)⟩
        (hfinite (π t))
    exact mul_ne_zero hw (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hterm : (support term).Finite := by
    refine Set.Finite.of_finite_fibers π (hweighted.subset himage) ?_
    intro a _
    refine ((hfinite a).image (Subtype.val : {t : T // π t = a} → T)).subset ?_
    intro t ht
    have hπ : π t = a := ht.2
    refine ⟨⟨t, hπ⟩, ?_, rfl⟩
    intro hz
    exact ht.1 (by simp [term, show b t = 0 from hz])
  refine ⟨hterm, ?_⟩
  rw [finsum_eq_sum _ hterm, finsum_eq_sum _ hweighted]
  have hmaps : ∀ t ∈ hterm.toFinset, π t ∈ hweighted.toFinset := by
    intro t ht
    exact hweighted.mem_toFinset.mpr (himage ⟨t, hterm.mem_toFinset.mp ht, rfl⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps term]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : w a ≠ 0 := by
    intro hz
    exact (hweighted.mem_toFinset.mp ha) (by simp [total, hz])
  have hs : support (fun t : {t : T // π t = a} => b t.val) ⊆
      ↑(hterm.toFinset.subtype fun t => π t = a) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_subtype, hterm.mem_toFinset]
    change w (π t.val) * (b t.val : ℂ) ≠ 0
    rw [t.property]
    exact mul_ne_zero hw (Complex.ofReal_ne_zero.mpr ht)
  calc
    _ = ∑ t ∈ hterm.toFinset.subtype (fun t => π t = a), term t.val :=
      (Finset.sum_subtype_eq_sum_filter term).symm
    _ = ∑ t ∈ hterm.toFinset.subtype (fun t => π t = a), w a * (b t.val : ℂ) :=
      Finset.sum_congr rfl fun t _ => by simp [term, t.property]
    _ = total a := by
      unfold total
      rw [finsum_eq_sum_of_support_subset _ hs, Complex.ofReal_sum, Finset.mul_sum]

end Langlands.Analysis
