import Langlands.Stabilization.Coefficient.TorusFixed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Counting fixed points by descending characters to the cokernel -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Multiplicative

universe u

variable {X : Type u} [AddCommGroup X]

/-- Pullback along `X → X / (θ - 1)X` identifies the dual of the cokernel with the
fixed characters, even when the cokernel is infinite. -/
def torusFixedEquiv (θ : X ≃ₗ[ℤ] X) :
    (Multiplicative (X ⧸ LinearMap.range (θ.toLinearMap - 1)) →* ℂˣ) ≃* torusFixed θ := by
  let S := LinearMap.range (θ.toLinearMap - 1)
  have hf (t : Multiplicative (X ⧸ S) →* ℂˣ) (x : X) :
      t (ofAdd (S.mkQ (θ x))) = t (ofAdd (S.mkQ x)) := by
    have h : S.mkQ (θ x) = S.mkQ x := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
    rw [h]
  have hk (t : torusFixed θ) : S ≤ LinearMap.ker t.val.toAdditiveRight.toIntLinearMap := by
    rintro _ ⟨x, rfl⟩
    change t.val.toAdditiveRight (θ x - x) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Additive.ofMul (t.property x)
  refine { toFun := fun t => ⟨t.comp S.mkQ.toAddMonoidHom.toMultiplicative, hf t⟩
           invFun := fun t => (S.liftQ _ (hk t)).toAddMonoidHom.toMultiplicativeLeft
           left_inv := ?_
           right_inv := fun _ => rfl
           map_mul' := fun _ _ => rfl }
  intro t
  apply MonoidHom.ext
  intro q
  obtain ⟨x, hx⟩ := S.mkQ_surjective q.toAdd
  rw [← ofAdd_toAdd q, ← hx]
  rfl

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- When `θ - 1` has nonzero determinant, the fixed characters are counted by
the index of its image in the character lattice. -/
theorem torusFixedPoints_card (θ : X ≃ₗ[ℤ] X) (h : LinearMap.det (θ.toLinearMap - 1) ≠ 0) :
    Nat.card (torusFixed θ) = (LinearMap.det (θ.toLinearMap - 1)).natAbs := by
  let d := θ.toLinearMap - 1
  have hi : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot]
    exact not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hc : (LinearMap.det d).natAbs = Nat.card (X ⧸ LinearMap.range d) :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective d hi).toAddEquiv
  have : Finite (X ⧸ LinearMap.range d) := Nat.finite_of_card_ne_zero
    (hc ▸ Int.natAbs_ne_zero.mpr h)
  rw [← Nat.card_congr (torusFixedEquiv θ).toEquiv, hc]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (X ⧸ LinearMap.range d)) ℂ

/-- Rational injectivity detects a nonzero integral determinant and hence gives
the finite fixed-point count. -/
theorem torusFixedPoints : TorusFixedPointsStatement.{u} := by
  intro X _ _ _ θ d
  constructor
  · rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
      LinearMap.det_baseChange]
    simp
  · intro h
    have hc := torusFixedPoints_card θ h
    exact ⟨Nat.finite_of_card_ne_zero (hc.symm ▸ Int.natAbs_ne_zero.mpr h), hc⟩

end Langlands.Stabilization.Coefficient
