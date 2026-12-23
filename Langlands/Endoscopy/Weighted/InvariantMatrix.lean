import Langlands.Endoscopy.Weighted.InvariantLinearAction

/-! # Matrices for twisted invariant coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCoordinates
open Nonstandard Ngo GradedSubstitution MvPolynomial

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {k : Type*} [Field k] {Γ : Type*} [Group Γ]
  (T : ToralGenerators k P) (δ : Γ →* P.Aut)

local notation "I" => Fin (Module.finrank ℤ U)

lemma expand_linear {σ : Type*} [Fintype σ] {p : MvPolynomial σ k} (h : IsHomogeneous p 1) :
    p = ∑ j, p.coeff (Finsupp.single j 1) • X j := by
  classical
  ext d
  rw [coeff_sum]
  by_cases hd : ∃ i, Finsupp.single i 1 = d
  · obtain ⟨i, rfl⟩ := hd
    simp [coeff_X, Finsupp.single_left_inj]
  · have hp : p.coeff d = 0 := by
      by_contra he
      have ht : Finsupp.weight (1 : σ → ℕ) d = 1 := h he
      have hn : d ≠ 0 := fun hz => by simp [hz] at ht
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (⇑d) ≠ (⇑(0 : σ →₀ ℕ)) from
        fun e => hn (DFunLike.coe_injective e))
      apply hd
      refine ⟨i, (single_of_weight (w := 1) (fun _ => Nat.zero_lt_one) hi ?_).symm⟩
      exact ht.le
    rw [hp]
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, coeff_X, ite_eq_right (fun hj => hd ⟨j, hj⟩), smul_zero]

/-- Row `i` gives the coefficients of the transported generator `i` in degree one. -/
def matrix (g : Γ) : Matrix I I k :=
  Matrix.of fun i j => (action T δ g (X i)).coeff (Finsupp.single j 1)

theorem matrix_zero (g : Γ) {i j : I} (h : T.degree j ≠ T.degree i) :
    matrix T δ g i j = 0 := by
  apply ((action_preserves T δ) g _ _ (isWeightedHomogeneous_X k T.degree i)).coeff_eq_zero
  rw [Finsupp.weight_single, one_smul]
  exact h

theorem matrix_one : matrix T δ 1 = 1 := by
  ext i j
  simp [matrix, map_one, coeff_X, Finsupp.single_left_inj, Matrix.one_apply]

variable {T δ}

theorem LinearAction.expand (h : LinearAction T δ) (g : Γ) (i : I) :
    action T δ g (X i) = ∑ j, matrix T δ g i j • X j := expand_linear (h g i)

theorem LinearAction.matrix_mul (h : LinearAction T δ) (a b : Γ) :
    matrix T δ (a * b) = matrix T δ b * matrix T δ a := by
  ext i j
  change (action T δ (a * b) (X i)).coeff _ = _
  rw [map_mul, Matrix.mul_apply]
  change (action T δ a (action T δ b (X i))).coeff _ = _
  rw [h.expand b, map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, coeff_smul]; rfl

theorem LinearAction.evaluate (h : LinearAction T δ) {R : Type*} [CommRing R] [Algebra k R]
    (g : Γ) (x : I → R) (i : I) : aeval x (action T δ g (X i)) =
      ∑ j, matrix T δ g i j • x j := by
  rw [h.expand, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, aeval_X]

variable (T δ)

/-- A tuple, possibly in a space of sections or jets, transforms like the generators. -/
def Compatible {R : Type*} [AddCommGroup R] [Module k R]
    (r : Γ →* Module.End k R) (x : I → R) : Prop :=
  ∀ g i, r g (x i) = ∑ j, matrix T δ g i j • x j

variable {T δ}

theorem LinearAction.rational_iff_matrix (h : LinearAction T δ)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Finite Γ] [Algebra k F] [Algebra k (SeparableClosure F)]
    [IsScalarTower k F (SeparableClosure F)] (π : UnramifiedQuotient F Γ)
    (x : I → SeparableClosure F) : RationalQuotient π δ (point T x) ↔
      ∀ (τ : Gal(SeparableClosure F/F)) i, τ (x i) = ∑ j, matrix T δ (π.proj τ) i j • x j := by
  rw [rational_iff]
  exact forall_congr' fun τ => forall_congr' fun i => by
    rw [← h.evaluate, action_apply, eq_comm]

end Langlands.Endoscopy.Weighted.InvariantCoordinates
