import Langlands.Endoscopy.Weighted.AuxiliaryFrobenius
import Mathlib.RingTheory.Trace.Basic

/-! # Equivariant integral lift of a regular toral residue point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralPoint
open Nonstandard Langlands.Galois.FiniteField

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {D : BasedDatum} {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Finite k] [Finite K]
    {O : Type*} [CommRing O]
    (w : Gal(K/k) →* (D.X ≃ₗ[ℤ] D.X)) (s : Gal(K/k) →* RingAut O)

/-- Regular toral point equivariant under the full residue Galois group. -/
theorem exists_regular_equivariant (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    (hq : Nat.card D.I < Nat.card k) :
    ∃ X : ToralPoint D K, ToralRegular X ∧ ∀ σ : Gal(K/k), ∀ χ, σ (X χ) = X (w σ χ) := by
  let φ := arithmetic k K
  have hp : (w φ)⁻¹ ^ Module.finrank k K = 1 := by
    rw [inv_pow, ← map_pow, ← arithmetic_order, pow_orderOf_eq_one, map_one, inv_one]
  obtain ⟨X, hX, hf⟩ := exists_regular_frobenius (D := D) k K (w φ)⁻¹ hp hW hq
  have hf' (χ : D.X) : φ (X χ) = X (w φ χ) := hf χ
  refine ⟨X, hX, fun σ χ => ?_⟩
  obtain ⟨n, rfl⟩ := arithmetic_generates k K σ
  suffices h : ∀ m : ℕ, (φ ^ m) (X χ) = X (w (φ ^ m) χ) from h n
  intro m
  induction m with
  | zero => rw [pow_zero, map_one]; rfl
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hf', map_mul]; rfl

section Sum
omit [Finite k] [Finite K]
variable [Fintype Gal(K/k)]

/-- Average an integral lift with a scalar whose residue has trace one. -/
def traceLift (a : O) (Y : D.X →ₗ[ℤ] O) : D.X →ₗ[ℤ] O :=
  ∑ σ : Gal(K/k), (s σ).toAddEquiv.toAddMonoidHom.toIntLinearMap.comp
    (a • Y.comp (w σ⁻¹).toLinearMap)

theorem traceLift_apply (a : O) (Y : D.X →ₗ[ℤ] O) (χ : D.X) :
    traceLift (D := D) w s a Y χ = ∑ σ : Gal(K/k), s σ (a * Y (w σ⁻¹ χ)) := by
  rw [traceLift, LinearMap.sum_apply]
  rfl

theorem traceLift_equivariant (a : O) (Y : D.X →ₗ[ℤ] O) (τ : Gal(K/k)) (χ : D.X) :
    s τ (traceLift (D := D) w s a Y χ) = traceLift (D := D) w s a Y (w τ χ) := by
  rw [traceLift_apply, traceLift_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have he : w (τ * σ)⁻¹ (w τ χ) = w σ⁻¹ χ := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [show (Equiv.mulLeft τ) σ = τ * σ from rfl, he, map_mul s, RingAut.mul_apply]

variable (q : O →+* K) (hs : ∀ σ x, q (s σ x) = σ (q x))

include hs in
theorem traceLift_reduce (a : O) (ha : ∑ σ : Gal(K/k), σ (q a) = 1)
    (X : ToralPoint D K) (hX : ∀ σ : Gal(K/k), ∀ χ, σ (X χ) = X (w σ χ))
    (Y : D.X →ₗ[ℤ] O) (hY : ∀ χ, q (Y χ) = X χ) (χ : D.X) :
    q (traceLift (D := D) w s a Y χ) = X χ := by
  have he (σ : Gal(K/k)) : w σ (w σ⁻¹ χ) = χ := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [traceLift_apply, map_sum]
  simp only [hs, map_mul, hY, hX, he, ← Finset.sum_mul, ha, one_mul]
end Sum

/-- A surjective equivariant reduction map admits an equivariant toral
point with regular reduction. No invertibility of the extension degree is needed. -/
theorem exists_lift_regular (q : O →+* K) (hq : Function.Surjective q)
    (hs : ∀ σ x, q (s σ x) = σ (q x))
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) (hcard : Nat.card D.I < Nat.card k) :
    ∃ Y : D.X →ₗ[ℤ] O, (∀ i, q (Y (D.datum.root i)) ≠ 0) ∧
      ∀ σ : Gal(K/k), ∀ χ, s σ (Y χ) = Y (w σ χ) := by
  classical
  obtain ⟨X, hX, he⟩ := exists_regular_equivariant (D := D) w hW hcard
  obtain ⟨Y, hY⟩ := Module.projective_lifting_property q.toAddMonoidHom.toIntLinearMap X hq
  obtain ⟨t, ht⟩ := Algebra.trace_surjective k K 1
  obtain ⟨a, rfl⟩ := hq t
  have ha : ∑ σ : Gal(K/k), σ (q a) = 1 := by
    rw [← trace_eq_sum_automorphisms, ht, map_one]
  refine ⟨traceLift (D := D) w s a Y, fun i => ?_, traceLift_equivariant (D := D) w s a Y⟩
  rw [traceLift_reduce w s q hs a ha X he Y (fun χ => LinearMap.congr_fun hY χ)]
  exact hX i

end Langlands.Endoscopy.Weighted.ToralPoint
