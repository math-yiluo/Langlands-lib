import Langlands.Representation.Category.FiniteIndexRestriction
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Complex.Basic

/-! # A rank bound for averaging in an irreducible representation -/

noncomputable section

namespace Langlands.KazhdanPatterson.QuadraticGauss

variable {A B V : Type*} [CommGroup A] [Group B] [AddCommGroup V] [Module ℂ V]

local notation "Q" => A ⧸ MonoidHom.range (powMonoidHom (α := A) 2)

/-- A sum of operators over square classes projects, up to scale, onto common invariants.
If each group element acts by a scalar times one of these operators or commutes with one
up to a nontrivial scalar, the sum has rank at most one, even after postcomposition. -/
theorem average [Fintype Q] (ρ : Representation ℂ B V) (hirr : ρ.IsIrreducible)
    (W : A → Module.End ℂ V) (hm : ∀ a b, W (a * b) = W a * W b)
    (hs : ∀ a, W (a ^ 2) = 1)
    (hd : ∀ b, (∃ a c, ρ b = (c : ℂ) • W a) ∨
      ∃ a c, (c : ℂ) ≠ 1 ∧ W a * ρ b = c • (ρ b * W a))
    (rep : Q → A) (hr : ∀ q, (↑(rep q) : Q) = q) (R : Module.End ℂ V) :
    Module.finrank ℂ (LinearMap.range (R * (∑ q : Q, W (rep q)))) ≤ 1 := by
  let E := ∑ q : Q, W (rep q)
  have heq {a b : A} (h : (↑a : Q) = ↑b) : W a = W b := by
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp h
    change y ^ 2 = a⁻¹ * b at hy
    rw [← mul_inv_cancel_left a b, ← hy, hm, hs, mul_one]
  have hleft (a : A) : W a * E = E := by
    unfold E
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft (↑a : Q))
    intro q
    rw [← hm]
    apply heq
    rw [QuotientGroup.mk_mul, hr, hr]
    rfl
  have hright (a : A) : E * W a = E := by
    have h : E * W a = W a * E := by
      unfold E
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [← hm, mul_comm (rep q), hm]
    rw [h, hleft]
  by_cases hE : E = 0
  · change Module.finrank ℂ (LinearMap.range (R * E)) ≤ 1
    rw [hE, mul_zero]
    rw [LinearMap.range_zero]
    exact finrank_le_one 0 fun w => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ : ∃ v, E v ≠ 0 := by
    by_contra! h
    exact hE (LinearMap.ext h)
  let w := E v
  have hw (a : A) : W a w = w := by
    change W a (E v) = E v
    rw [← Module.End.mul_apply, hleft]
  let S := Submodule.span ℂ ({R (E w)} : Set V)
  have hspan : (⊤ : Submodule ℂ V) ≤ S.comap (R * E) := by
    rw [← FiniteIndexRestriction.span_orbit_eq_top ρ hirr hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change R (E (ρ b w)) ∈ S
    rcases hd b with ⟨a, c, hc⟩ | ⟨a, c, hne, hc⟩
    · rw [hc, LinearMap.smul_apply, hw, map_smul, map_smul]
      exact S.smul_mem c (Submodule.subset_span (Set.mem_singleton _))
    · have h : E (ρ b w) = c • E (ρ b w) := by
        calc
          E (ρ b w) = (E * W a) (ρ b w) := by rw [hright]
          _ = E ((W a * ρ b) w) := rfl
          _ = _ := by rw [hc, LinearMap.smul_apply, Module.End.mul_apply, hw, map_smul]
      have hz : E (ρ b w) = 0 := by
        by_contra hn
        exact hne ((smul_left_injective ℂ hn) (h.symm.trans (one_smul ℂ _).symm))
      rw [hz, map_zero]
      exact S.zero_mem
  refine finrank_le_one
    (⟨R (E w), w, rfl⟩ : LinearMap.range (R * E)) ?_
  rintro ⟨_, x, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (R * E) x ∈ S from hspan (show x ∈ (⊤ : Submodule ℂ V) from trivial))
  exact ⟨c, Subtype.ext hc⟩

end Langlands.KazhdanPatterson.QuadraticGauss
