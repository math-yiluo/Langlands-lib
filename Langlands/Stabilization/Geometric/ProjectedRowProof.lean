import Langlands.Stabilization.Geometric.ProjectedRow

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- Contraction of rows that are fibre sums of a finite family. The rows `f`
need only be fibre sums on the support of `l`, which may be infinite; the
product `l * f` still has finite support, and its sum is a sum over the family. -/
private theorem contract_rows {B E : Type*} [Fintype B] [DecidableEq E]
    (p : B → E) (a : B → ℂ)
    (l f : E → ℂ) (h : ∀ e, l e ≠ 0 → f e = ∑ b with p b = e, a b) :
    (Function.support (fun e => l e * f e)).Finite ∧
    (∑ᶠ e, l e * f e) = ∑ b, l (p b) * a b := by
  have he (e : E) : l e * f e = ∑ b with p b = e, l (p b) * a b := by
    have ht : l e * f e = l e * ∑ b with p b = e, a b := by
      by_cases h0 : l e = 0
      · simp only [h0, zero_mul]
      · rw [h e h0]
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
  constructor
  · apply (Set.finite_range p).subset
    intro e he'
    change l e * f e ≠ 0 at he'
    rw [he] at he'
    obtain ⟨b, hb, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  · exact (finsum_congr he).trans (finsum_sum_filter p Finset.univ _)

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)

theorem productClass_eq_iff (c : A.ζ.OrbitalClass A.V) (d : A.Z.unramifiedClasses A.V S)
    (e : A.D.Γ) (k : A.Z.unramifiedClasses A.V S) :
    Y.D.orbital (Y.P.productClass c d) = Y.I.product e k ↔ A.D.orbital c = e ∧ d = k := by
  have h : Y.D.orbital (Y.P.productClass c d) = Y.I.product (A.D.orbital c) d :=
    (Finsupp.single_left_inj (one_ne_zero : (1 : ℂ) ≠ 0)).mp
      ((Y.P.pair_orbital c d).symm.trans (Y.I.pair_eq _ _))
  rw [h]
  constructor
  · intro hh
    exact Prod.mk.inj (Y.I.product_injective (a₁ := (A.D.orbital c, d)) (a₂ := (e, k)) hh)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem row_unrestricted (hY : Y.C.EllipticInputs)
    (R : A.Z.unramifiedClasses A.V S → ℂ) (e : A.D.Γ) :
    Y.row R e = ∑ᶠ k, Y.C.aEll (Y.I.product e k) * R k := by
  rw [row, finsum_mem_def, Set.indicator_eq_self.mpr]
  intro k hk
  have ha := (hY.1 (Y.I.product e k) (left_ne_zero_of_mul hk)).1
  refine ⟨e, Y.I.product e k, ?_, ha⟩
  rw [Y.I.pair_eq]
  simp

end CoefficientCase.Enlargement

theorem projectedRow : ProjectedRowStatement.{u,v,w,r,t} := by
  intro F _ _ _ A S Y B _ c d a l R hY ha
  have hrow (e : A.D.Γ) (he : l e ≠ 0) : Y.FiniteRow R e ∧
      Y.row R e = ∑ b with A.D.orbital (c b) = e, a b * R (d b) := by
    let s := Finset.univ.filter fun b => A.D.orbital (c b) = e
    have hk (k : A.Z.unramifiedClasses A.V S) :
        Y.C.aEll (Y.I.product e k) * R k = ∑ b ∈ s with d b = k, a b * R (d b) := by
      rw [ha e he, Finset.sum_mul]
      have hs : (Finset.univ.filter fun b =>
          Y.D.orbital (Y.P.productClass (c b) (d b)) = Y.I.product e k) =
          s.filter fun b => d b = k := by
        ext b
        simp only [s, Finset.filter_filter, Finset.mem_filter, Y.productClass_eq_iff]
      rw [hs]
      exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
    constructor
    · apply (Set.finite_range d).subset
      rintro k ⟨_, hn⟩
      rw [hk] at hn
      obtain ⟨b, hb, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    · rw [Y.row_unrestricted hY]
      exact (finsum_congr hk).trans (finsum_sum_filter d s _)
  exact ⟨hrow, contract_rows (fun b => A.D.orbital (c b)) (fun b => a b * R (d b))
    l (Y.row R) (fun e he => (hrow e he).2)⟩

end Langlands.Stabilization.Geometric
