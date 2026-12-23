import Langlands.Endoscopy.Weighted.InvariantMatrix

/-! # Equivariant interpolation of twisted invariant coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCoordinates
open Ngo

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {k : Type*} [Field k] {Γ : Type*} [Group Γ]
  (T : ToralGenerators k P) (δ : Γ →* P.Aut)
  {R S : Type*} [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S]
  (r : Γ →* Module.End k R) (s : Γ →* Module.End k S)

local notation "I" => Fin (Module.finrank ℤ U)

/-- Sum over the action on the section space and the inverse action on generators. -/
def average [Fintype Γ] (x : I → R) (i : I) : R :=
  (Fintype.card Γ : k)⁻¹ • ∑ a : Γ, r a⁻¹ (∑ j, matrix T δ a i j • x j)

variable {T δ r s}

theorem LinearAction.compatible_average [Fintype Γ] (h : LinearAction T δ)
    (r : Γ →* Module.End k R) (x : I → R) : Compatible T δ r (average T δ r x) := by
  intro g i
  unfold average
  rw [map_smul, map_sum]
  simp_rw [smul_comm (matrix T δ g i _) (Fintype.card Γ : k)⁻¹, ← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
  intro a
  change _ = r g (r (a * g)⁻¹ (∑ j, matrix T δ (a * g) i j • x j))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
    h.matrix_mul]
  simp_rw [← map_smul, ← map_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]

theorem Compatible.average_eq [Fintype Γ] (hu : IsUnit (Nat.card Γ : k)) {x : I → R}
    (h : Compatible T δ r x) (i : I) : average T δ r x i = x i := by
  have he (a : Γ) : r a⁻¹ (∑ j, matrix T δ a i j • x j) = x i := by
    rw [← h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [Nat.card_eq_fintype_card] at hu
  unfold average
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hu.ne_zero, one_smul]

private theorem pair_sum_mem {J : Type*} [Fintype J] (A : Submodule k (R × S))
    {x : J → R} {y : J → S} (h : ∀ j, (x j, y j) ∈ A) : (∑ j, x j, ∑ j, y j) ∈ A := by
  have he : (∑ j, (x j, y j)) = (∑ j, x j, ∑ j, y j) := by
    ext
    · exact map_sum (LinearMap.fst k R S) (fun j => (x j, y j)) _
    · exact map_sum (LinearMap.snd k R S) (fun j => (x j, y j)) _
  rw [← he]
  exact A.sum_mem fun j _ => h j

/-- Linear constraints on section and jet values can vary with the generator degree. -/
theorem average_mem [Fintype Γ] (E : ℕ → Submodule k (R × S))
    (hst : ∀ d g u v, (u, v) ∈ E d → (r g u, s g v) ∈ E d)
    {x : I → R} {y : I → S} (he : ∀ i, (x i, y i) ∈ E (T.degree i)) (i : I) :
    (average T δ r x i, average T δ s y i) ∈ E (T.degree i) := by
  have hh (a : Γ) : (r a⁻¹ (∑ j, matrix T δ a i j • x j),
      s a⁻¹ (∑ j, matrix T δ a i j • y j)) ∈ E (T.degree i) := by
    apply hst
    have hm (j : I) : matrix T δ a i j • (x j, y j) ∈ E (T.degree i) := by
      by_cases h : T.degree j = T.degree i
      · rw [← h]
        exact Submodule.smul_mem _ _ (he j)
      · rw [matrix_zero T δ a h, zero_smul]
        exact Submodule.zero_mem _
    exact pair_sum_mem _ hm
  unfold average
  rw [← Prod.smul_mk]
  exact Submodule.smul_mem _ _ (pair_sum_mem _ hh)

/-- Independent lifts through stable linear constraints yield a simultaneous equivariant lift. -/
theorem Compatible.interpolate [Finite Γ] (h : LinearAction T δ) (hu : IsUnit (Nat.card Γ : k))
    (E : ℕ → Submodule k (R × S))
    (hst : ∀ d g u v, (u, v) ∈ E d → (r g u, s g v) ∈ E d)
    {y : I → S} (hy : Compatible T δ s y)
    (hl : ∀ i, ∃ z, (z, y i) ∈ E (T.degree i)) :
    ∃ x : I → R, Compatible T δ r x ∧ ∀ i, (x i, y i) ∈ E (T.degree i) := by
  let := Fintype.ofFinite Γ
  choose z hz using hl
  refine ⟨_, h.compatible_average r z, fun i => ?_⟩
  have hm := average_mem (δ := δ) E hst hz i
  rwa [hy.average_eq hu] at hm

end Langlands.Endoscopy.Weighted.InvariantCoordinates
