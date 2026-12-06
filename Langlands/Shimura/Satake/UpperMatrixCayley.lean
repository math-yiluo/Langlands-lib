import Langlands.Shimura.Satake.UpperMatrixCayleyStatement
import Mathlib.Tactic.NoncommRing

/-! # Finite Cayley series identities -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {P : Type*}

theorem upperMatrixCayley (F : P → Type*) [∀ w, Ring (F w)]
    [∀ w, Algebra ℚ (F w)] (n : ℕ) : UpperMatrixCayleyStatement F n := by
  constructor
  · intro r X hX
    have hF : MatrixDepth 1 (upperCayleySeries r X) := by
      unfold upperCayleySeries
      exact hX.mul (MatrixDepth.sum _ _ fun k _ => by
        simpa using ((hX.smul r).mono (a := 0) (by omega)).pow k)
    have hrel : upperCayleySeries r X * (1 - r • X) = X := by
      rw [upperCayleySeries, mul_assoc, upperGeometricSum_mul_one_sub (hX.smul r), mul_one]
    refine ⟨hF, hrel, ?_⟩
    have hcancel : (1 + r • upperCayleySeries r X) * (1 - r • X) = 1 := by
      rw [add_mul, one_mul, smul_mul_assoc, hrel]
      abel
    have hsum : upperGeometricSum ((-r) • upperCayleySeries r X) = 1 - r • X := by
      have hsum_inv := upperGeometricSum_mul_one_sub (hF.smul (-r))
      rw [neg_smul, sub_neg_eq_add] at hsum_inv
      calc
        _ = upperGeometricSum ((-r) • upperCayleySeries r X) *
            ((1 + r • upperCayleySeries r X) * (1 - r • X)) := by rw [hcancel, mul_one]
        _ = _ := by
          rw [← mul_assoc, neg_smul, hsum_inv, one_mul]
    calc
      upperCayleySeries (-r) (upperCayleySeries r X) =
          upperCayleySeries r X * upperGeometricSum ((-r) • upperCayleySeries r X) := rfl
      _ = X := by rw [hsum, hrel]
  · intro r d X Y hX hY hXY
    have hdiff : MatrixDepth (F := F) (n := n) d (r • X - r • Y) := by
      rw [← smul_sub]
      exact hXY.smul r
    have hgeom := upperGeometricSum_sub_depth ((hX.smul r).mono (a := 0) (by omega))
      ((hY.smul r).mono (a := 0) (by omega)) hdiff
    have hpos := upperGeometricSum_sub_one_depth (hX.smul r)
    unfold upperCayleySeries
    rw [show X * upperGeometricSum (r • X) - Y * upperGeometricSum (r • Y) - (X - Y) =
      (X - Y) * (upperGeometricSum (r • X) - 1) +
        Y * (upperGeometricSum (r • X) - upperGeometricSum (r • Y)) by noncomm_ring]
    exact (hXY.mul hpos).add ((hY.mul hgeom).mono (by omega))

end Langlands.Shimura.KottwitzUnramified.Satake
