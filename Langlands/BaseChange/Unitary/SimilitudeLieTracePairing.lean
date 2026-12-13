import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! # An invariant pairing on the similitude Lie algebra

The sum of the left-regular trace form and its pullback by the involution
restricts to a nondegenerate form on the similitude Lie algebra.
-/

noncomputable section

open Langlands.HarmonicAnalysis.UnitConjugation

set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private def involutionTrace (σ : AlgebraInvolution F A) : LinearMap.BilinForm F A :=
  traceFormPairing F A + (traceFormPairing F A).comp σ.linear σ.linear

private theorem involutionTrace_apply (σ : AlgebraInvolution F A) (x y : A) :
    involutionTrace σ x y = traceFormPairing F A x y + traceFormPairing F A (σ x) (σ y) :=
  rfl

private theorem involutionTrace_swap (σ : AlgebraInvolution F A) (x y : A) :
    involutionTrace σ x y = involutionTrace σ y x := by
  simp only [involutionTrace_apply, traceFormPairing_comm y x,
    traceFormPairing_comm (σ y) (σ x)]

private theorem involutionTrace_involution (σ : AlgebraInvolution F A) (x y : A) :
    involutionTrace σ (σ x) (σ y) = involutionTrace σ x y := by
  simp only [involutionTrace_apply, σ.apply_apply, add_comm]

private theorem involutionTrace_separates [CharZero F] [FiniteDimensional F A] [IsSemisimpleRing A]
    (σ : AlgebraInvolution F A) (x : A) (hx : ∀ y, involutionTrace σ x y = 0) : x = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := exists_mul_mul_eq_self x
  have he : x * y * (x * y) = x * y := by rw [← mul_assoc, hy]
  have he0 : x * y ≠ 0 := by
    intro h
    apply hne
    rw [← hy, h, zero_mul]
  have he' : σ (x * y) * σ (x * y) = σ (x * y) := by
    rw [← σ.apply_mul, he]
  have hL : IsIdempotentElem (Algebra.lmul F A (x * y)) := by
    rw [IsIdempotentElem, ← _root_.map_mul, he]
  have hL' : IsIdempotentElem (Algebra.lmul F A (σ (x * y))) := by
    rw [IsIdempotentElem, ← _root_.map_mul, he']
  have hr := (LinearMap.IsIdempotentElem.isProj_range _ hL).trace
  have hr' := (LinearMap.IsIdempotentElem.isProj_range _ hL').trace
  have h := hx y
  rw [involutionTrace_apply, traceFormPairing_comm (σ x) (σ y), traceFormPairing_apply,
    traceFormPairing_apply, ← σ.apply_mul, hr, hr',
    ← Nat.cast_add, Nat.cast_eq_zero, Nat.add_eq_zero_iff] at h
  apply trace_lmul_ne_zero_of_mul_self (F := F) he he0
  rw [hr, h.1, Nat.cast_zero]

variable {S : Type*} [Field S] [Algebra F S] [Algebra S A] [IsScalarTower F S A]

private def involutionRestrict (σ : AlgebraInvolution S A) : AlgebraInvolution F A where
  linear := σ.linear.restrictScalars F
  map_one := σ.map_one
  map_mul := σ.map_mul
  involutive := σ.involutive

variable (F) (σ : AlgebraInvolution S A)

local notation "W" => σ.similitudeLieAlgebra.toSubmodule.restrictScalars F

/-- The trace form over the base field, restricted to the similitude Lie
algebra over the coefficient field. -/
def similitudeLieTracePairing : LinearMap.BilinForm F W :=
  (involutionTrace (involutionRestrict σ)).comp (W).subtype (W).subtype

theorem similitudeLieTracePairing_nondegenerate [CharZero F] [FiniteDimensional F A]
    [Nontrivial A] [IsSemisimpleRing A] : (similitudeLieTracePairing F σ).Nondegenerate := by
  let τ : AlgebraInvolution F A := involutionRestrict σ
  let b := involutionTrace τ
  have hleft (x : W) (hx : ∀ y, similitudeLieTracePairing F σ x y = 0) : x = 0 := by
    let X : A := x
    obtain ⟨c, hc⟩ := (σ.mem_similitudeLieAlgebra_iff X).mp x.property
    have hc0 : c = 0 := by
      by_contra hne
      let a := algebraMap S A c
      let d := algebraMap S A c⁻¹
      have hd : τ d = d := σ.apply_algebraMap _
      have ha : τ a = a := σ.apply_algebraMap _
      let z : W :=
        ⟨d, (σ.mem_similitudeLieAlgebra_iff d).mpr ⟨c⁻¹ + c⁻¹, by
          rw [σ.apply_algebraMap, _root_.map_add]⟩⟩
      have hz : b X d = 0 := hx z
      have hσXd : b (σ X) d = b X d := by
        change b (τ X) d = b X d
        exact (congrArg (b (τ X)) hd.symm).trans (involutionTrace_involution τ X d)
      have h : b (X + σ X) d = 0 := by
        rw [map_add, LinearMap.add_apply, hσXd, hz, add_zero]
      rw [hc] at h
      change involutionTrace τ a d = 0 at h
      have had : a * d = 1 := by
        change algebraMap S A c * algebraMap S A c⁻¹ = 1
        rw [← _root_.map_mul, mul_inv_cancel₀ hne, _root_.map_one]
      rw [involutionTrace_apply, ha, hd, traceFormPairing_apply, had, ← two_mul] at h
      exact mul_ne_zero (by norm_num) (trace_lmul_ne_zero_of_mul_self (one_mul 1) one_ne_zero) h
    have hskew : σ X = -X := by
      rw [hc0, map_zero] at hc
      exact eq_neg_of_add_eq_zero_right hc
    apply Subtype.ext
    apply involutionTrace_separates τ X
    intro y
    let z : W :=
      ⟨y - σ y, (σ.mem_similitudeLieAlgebra_iff _).mpr ⟨0, by
        rw [σ.linear.map_sub, σ.apply_apply, map_zero]
        abel⟩⟩
    have hz : b X (y - σ y) = 0 := hx z
    have hy : -b X (σ y) = b X y := by
      have h : b (σ X) (σ y) = b X y := involutionTrace_involution τ X y
      rwa [hskew, map_neg, LinearMap.neg_apply] at h
    rw [map_sub, sub_eq_add_neg, hy, ← two_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  exact (involutionTrace_swap τ (y : A) (x : A)).trans (hy x)

private theorem traceFormPairing_algEquiv (e : A ≃ₐ[F] A) (x y : A) :
    traceFormPairing F A (e x) (e y) = traceFormPairing F A x y := by
  rw [traceFormPairing_apply, traceFormPairing_apply, ← _root_.map_mul]
  have ht : (e.toLinearEquiv.conj (Algebra.lmul F A (x * y))) =
      Algebra.lmul F A (e (x * y)) := by
    ext z
    change e ((x * y) * e.symm z) = e (x * y) * z
    rw [_root_.map_mul, e.apply_symm_apply]
  rw [← ht, LinearMap.trace_conj']

/-- An algebra automorphism commuting with the involution is an isometry
on the similitude Lie algebra. -/
theorem similitudeLieTracePairing_isometry
    (e : A ≃ₐ[F] A) (he : ∀ x, σ (e x) = e (σ x))
    (x y x' y' : W) (hx : (x' : A) = e x) (hy : (y' : A) = e y) :
    similitudeLieTracePairing F σ x' y' = similitudeLieTracePairing F σ x y := by
  let τ : AlgebraInvolution F A := involutionRestrict σ
  have hτ (z : A) : τ (e z) = e (τ z) := he z
  change involutionTrace τ (x' : A) (y' : A) = involutionTrace τ (x : A) (y : A)
  rw [hx, hy, involutionTrace_apply, involutionTrace_apply, hτ, hτ,
    traceFormPairing_algEquiv (F := F), traceFormPairing_algEquiv (F := F)]

end Langlands.Shimura.AlgebraInvolution
