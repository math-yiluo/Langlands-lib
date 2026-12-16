import Langlands.Cohomology.Tate.NormZeroCocycle

/-! # Proof of the norm-zero cocycle and evaluation formulas -/

noncomputable section

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

universe u

namespace Langlands.Tate

variable {R G : Type u} [CommRing R] [Group G] (A D : Rep.{u} R G)

private lemma cocycleDifference (a : cocycles₂ A) (g h t : G) :
    A.ρ g (a (h, t)) - a (g * h, t) + a (g, h * t) = a (g, h) :=
  sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property g h t)

private lemma contractRight_tmul (f : D →ₗ[R] R) (v : A) (w : D) :
    contractRight A D f (v ⊗ₜ[R] w) = f w • v := by
  rw [contractRight, TensorProduct.lift.tmul]
  rfl

private lemma dualWeight (x : D) (b : G → D →ₗ[R] R) (hb : IsDualCocycle D b) (g y : G) :
    b y⁻¹ x = b g (D.ρ (g * y) x) + b (g * y)⁻¹ x := by
  have hy : (g * y)⁻¹ * g = y⁻¹ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [add_comm]
  simpa only [hy, inv_inv] using hb (g * y)⁻¹ g x

variable [Fintype G]

private lemma sum_mulLeft {M : Type u} [AddCommMonoid M] (h : G) (f : G → M) :
    (∑ t : G, f (h * t)) = ∑ t : G, f t :=
  Equiv.sum_comp (Equiv.mulLeft h) f

private lemma action_normZeroCochain (a : cocycles₂ A) (x : D) (g h : G) :
    (A ⊗ D).ρ g (normZeroCochain A D a x h) =
      ∑ t : G, A.ρ g (a (h, t)) ⊗ₜ[R] D.ρ (g * (h * t)) x := by
  unfold normZeroCochain
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Rep.ρ_mul (A := D) g (h * t), LinearMap.comp_apply]
  exact TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _

private lemma normZeroCochain_mem (a : cocycles₂ A) (x : D) (hx : (∑ g : G, D.ρ g x) = 0) :
    normZeroCochain A D a x ∈ cocycles₁ (A ⊗ D) := by
  apply (mem_cocycles₁_def (A := A ⊗ D) _).mpr
  intro g h
  rw [action_normZeroCochain]
  unfold normZeroCochain
  rw [← sum_mulLeft h (fun t => a (g, t) ⊗ₜ[R] D.ρ (g * t) x),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ t : G, a (g, h) ⊗ₜ[R] D.ρ ((g * h) * t) x := by
      apply Finset.sum_congr rfl
      intro t _
      rw [mul_assoc, ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul, cocycleDifference]
    _ = 0 := by
      rw [← TensorProduct.tmul_sum, sum_mulLeft (g * h) (fun t => D.ρ t x), hx,
        TensorProduct.tmul_zero]

private lemma evaluation_primitive (a : cocycles₂ A) (x : D) (b : G → D →ₗ[R] R)
    (hb : IsDualCocycle D b) :
    ∃ k : G → A, ∀ g h : G, d₁₂ A k (g, h) =
      evaluationCup A D b (normZeroCochain A D a x) (g, h) + (∑ s : G, b s x) • a (g, h) := by
  let k (g : G) : A := ∑ t : G, b (g * t)⁻¹ x • a (g, t)
  refine ⟨k, ?_⟩
  intro g h
  change A.ρ g (k h) - k (g * h) + k g =
    contractRight A D (b g) ((A ⊗ D).ρ g (normZeroCochain A D a x h)) + _
  have hsum : (∑ t : G, b (g * h * t)⁻¹ x) = ∑ s : G, b s x :=
    (sum_mulLeft (g * h) (fun t => b t⁻¹ x)).trans
      (Equiv.sum_comp (Equiv.inv G) (fun s => b s x))
  unfold k
  rw [action_normZeroCochain, map_sum, map_sum,
    ← sum_mulLeft h (fun t => b (g * t)⁻¹ x • a (g, t)), ← hsum, Finset.sum_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, contractRight_tmul, mul_assoc, dualWeight D x b hb g (h * t),
    add_smul, add_sub_assoc, add_assoc, ← smul_sub, ← smul_add, cocycleDifference]

/-- The tensor cochain of a norm-zero vector is a cocycle, and its evaluation cup
with a dual cocycle represents the original class scaled by `dualSum`. -/
theorem normZeroCocycle : NormZeroCocycleStatement.{u} := by
  intro R G _ _ _ A D a x hx
  refine ⟨normZeroCochain_mem A D a x hx, ?_⟩
  intro b hb
  obtain ⟨k, hk⟩ := evaluation_primitive A D a x b hb
  let dk : cocycles₂ A := ⟨d₁₂ A k, d₁₂_apply_mem_cocycles₂ k⟩
  refine ⟨dk + dualSum D b x • a, ?_, ?_⟩
  · funext ⟨g, h⟩
    change d₁₂ A k (g, h) + dualSum D b x • a (g, h) = _
    rw [hk, dualSum, neg_smul, add_neg_cancel_right]
  · have hdk : H2π A dk = 0 := (H2π_eq_zero_iff dk).mpr ⟨k, rfl⟩
    rw [map_add, map_smul, hdk, zero_add]

end Langlands.Tate
