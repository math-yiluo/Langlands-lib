import Langlands.Group.FormSelfAdjointMean
import Langlands.Group.PolynomialStarCompactConjugacy
import Mathlib.GroupTheory.OrderOfElement

/-! # Unitary conjugation inside a polynomial normalizer -/

open Matrix Langlands.Group.AlgebraicMatrixPowers

namespace Langlands.Endoscopy.Data

section Normalizer

variable {M : Type*} [Group M] {G : Subgroup M}

private lemma normalizes_iff {a : M} :
    a ∈ Subgroup.normalizer (G : Set M) ↔
      ∀ g ∈ G, a * g * a⁻¹ ∈ G ∧ a⁻¹ * g * a ∈ G := by
  constructor
  · intro ha g hg
    exact ⟨(Subgroup.mem_normalizer_iff.mp ha g).mp hg,
      (Subgroup.mem_normalizer_iff''.mp ha g).mp hg⟩
  · intro h
    refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨fun hg => (h g hg).1, ?_⟩
    intro hg
    simpa [mul_assoc] using (h _ hg).2

private lemma normalizer_closed [TopologicalSpace M] [IsTopologicalGroup M]
    (hc : IsClosed (G : Set M)) : IsClosed (Subgroup.normalizer (G : Set M) : Set M) := by
  have h : (Subgroup.normalizer (G : Set M) : Set M) =
      ⋂ g : G, ((fun a : M => a * (g : M) * a⁻¹) ⁻¹' (G : Set M)) ∩
        ((fun a : M => a⁻¹ * (g : M) * a) ⁻¹' (G : Set M)) := by
    ext a
    simp only [SetLike.mem_coe, normalizes_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Subtype.forall]
  rw [h]
  exact isClosed_iInter fun _ => (hc.preimage (by fun_prop)).inter (hc.preimage (by fun_prop))

private lemma star_normalizes [StarMul M] (hs : ∀ g ∈ G, star g ∈ G)
    (a : M) (ha : a ∈ Subgroup.normalizer (G : Set M)) :
    star a ∈ Subgroup.normalizer (G : Set M) := by
  refine normalizes_iff.mpr fun g hg => ?_
  obtain ⟨h₁, h₂⟩ := normalizes_iff.mp ha _ (hs _ hg)
  exact ⟨by simpa only [star_mul, star_inv, star_star, mul_assoc] using hs _ h₂,
    by simpa only [star_mul, star_inv, star_star, mul_assoc] using hs _ h₁⟩

private lemma normalizes_of_finite_order {d : M} (hd : IsOfFinOrder d)
    (h : ∀ g ∈ G, d * g * d⁻¹ ∈ G) : d ∈ Subgroup.normalizer (G : Set M) := by
  refine normalizes_iff.mpr fun g hg => ⟨h _ hg, ?_⟩
  have hp (k : ℕ) : d ^ k * g * (d ^ k)⁻¹ ∈ G := by
    induction k with
    | zero => simpa using hg
    | succ k ih => simpa only [pow_succ', _root_.mul_inv_rev, mul_assoc] using h _ ih
  obtain ⟨k, hk⟩ := hd.mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers d).inv_mem (Subgroup.mem_zpowers d))
  simpa only [hk, inv_inv] using hp k

end Normalizer

/-- A finite-order element preserving a closed star-stable polynomial matrix subgroup by
conjugation becomes unitary after a change of basis normalizing that subgroup. -/
theorem exists_normalizer_conj_unitary {n : ℕ} (G : Subgroup (GL (Fin n) ℂ))
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) (hGP : IsPolynomiallyDefined G)
    (hGs : ∀ g ∈ G, star g ∈ G) {d : GL (Fin n) ℂ} {m : ℕ}
    (hm : 0 < m) (hdm : d ^ m = 1) (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) :
    ∃ a : GL (Fin n) ℂ, (∀ g ∈ G, a * g * a⁻¹ ∈ G) ∧ (∀ g ∈ G, a⁻¹ * g * a ∈ G) ∧
      (a⁻¹ * d * a : GL (Fin n) ℂ).val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hd : IsOfFinOrder d := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hdm⟩
  have hc : IsCompact (Subgroup.zpowers d : Set (GL (Fin n) ℂ)) := by
    rw [← hd.powers_eq_zpowers]
    exact hd.finite_powers.isCompact
  obtain ⟨a, ha, hu⟩ := Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary
    _ (Subgroup.zpowers d) (normalizer_closed hGc)
    (Langlands.Group.FormSelfAdjointMean.isPolynomiallyDefined_normalizer G hGP)
    (star_normalizes hGs) hc (Subgroup.zpowers_le.mpr (normalizes_of_finite_order hd hdG))
  exact ⟨a, fun g hg => (normalizes_iff.mp ha g hg).1,
    fun g hg => (normalizes_iff.mp ha g hg).2, hu d (Subgroup.mem_zpowers d)⟩

end Langlands.Endoscopy.Data
