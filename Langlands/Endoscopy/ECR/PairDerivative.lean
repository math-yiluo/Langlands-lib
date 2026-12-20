import Langlands.Endoscopy.Packet.CuspidalDerivative
import Mathlib.Tactic.Ring

/-! # The derivative of an induction by centered segments -/

namespace Langlands.Endoscopy.ECR
open scoped Classical
variable {U : Type*}

/-- One-cuspidal projections of Tadić's formula. `A` induces by the full
segment, `L` and `R` by the two single deletions, `B` by the double deletion.
`F` takes the undivided derivative at the positive endpoint. -/
structure PairDerivative (F A L R B : Module.End ℕ (U →₀ ℕ)) : Prop where
  full : ∀ v, F (A v) = A (F v) + (L v + R v)
  left : ∀ v, F (L v) = L (F v) + B v
  right : ∀ v, F (R v) = R (F v) + B v
  inner : ∀ v, F (B v) = B (F v)

namespace PairDerivative
variable {F A L R B : Module.End ℕ (U →₀ ℕ)} (H : PairDerivative F A L R B)
include H

theorem once (v : U →₀ ℕ) : F ((L + R) v) = (L + R) (F v) + 2 • B v := by
  rw [LinearMap.add_apply, map_add, H.left, H.right, LinearMap.add_apply, two_smul]
  exact add_add_add_comm _ _ _ _

/-- In an undivided power, the two endpoints can be taken at any ordered
pair of distinct steps. -/
theorem expansion (v : U →₀ ℕ) (n : ℕ) :
    (F ^ (n+2)) (A v) = A ((F ^ (n+2)) v) + (n+2) • (L + R) ((F ^ (n+1)) v) +
      ((n+2)*(n+1)) • B ((F ^ n) v) := by
  have ha (w : U →₀ ℕ) : F (A w) = A (F w) + (L + R) w := H.full w
  induction n with
  | zero =>
    simp only [zero_add, mul_one, pow_zero, Module.End.one_apply, pow_one, sq,
      Module.End.mul_apply, ha, map_add, H.once, two_smul]
    ac_rfl
  | succ n ih =>
    have h : (n+1+2)*(n+1+1) = (n+2)*2 + (n+2)*(n+1) := by ring
    rw [pow_succ' F (n+2), Module.End.mul_apply, ih, map_add, map_add, ha,
      map_smul, H.once, smul_add, smul_smul, map_smul, H.inner, Module.End.mul_apply,
      pow_succ' F (n+1), Module.End.mul_apply, pow_succ' F n, Module.End.mul_apply,
      h, add_smul ((n+2)*2) ((n+2)*(n+1)), succ_nsmul _ (n+2)]
    rw [← add_assoc (A _ + _) _ _, add_assoc (A _), add_comm ((L + R) _), add_assoc]

/-- A zero at the upper bound propagates both ways if induction by
the shortened segment preserves nonzero positive classes. -/
theorem zero_iff (v : U →₀ ℕ) (n : ℕ) (hb : ∀ w, B w = 0 → w = 0) :
    (F ^ (n+2)) (A v) = 0 ↔ (F ^ n) v = 0 := by
  rw [H.expansion]
  constructor
  · intro h
    apply hb
    ext a
    have e := congrArg (fun x : U →₀ ℕ => x a) h
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
      Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.succ_ne_zero, false_or] at e
    exact e.2
  · intro h
    rw [pow_succ' F (n+1), Module.End.mul_apply, pow_succ' F n, Module.End.mul_apply, h]
    simp

theorem top {v w : U →₀ ℕ} {n : ℕ} (hz : (F ^ (n+1)) v = 0)
    (hw : (F ^ n) v = n.factorial • w) :
    (F ^ (n+2)) (A v) = (n+2).factorial • B w := by
  rw [H.expansion, pow_succ' F (n+1), Module.End.mul_apply, hz, hw, map_zero,
    map_zero, map_zero, smul_zero, zero_add, zero_add, map_smul, smul_smul,
    Nat.factorial_succ, Nat.factorial_succ, Nat.mul_assoc]

/-- Repeated pair induction transports the divided derivative without a
scalar factor. The upper vanishing is an input at the final representation. -/
theorem iterate {v w : U →₀ ℕ} {n : ℕ} (l : ℕ) (hb : ∀ u, B u = 0 → u = 0)
    (hz : (F ^ (n+2*l+1)) ((A ^ l) v) = 0) (hw : (F ^ n) v = n.factorial • w) :
    (F ^ (n+2*l)) ((A ^ l) v) = (n+2*l).factorial • (B ^ l) w := by
  induction l with
  | zero => simpa using hw
  | succ l ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ' A, Module.End.mul_apply,
      show n+2*l+2+1 = n+2*l+1+2 by rfl, H.zero_iff _ _ hb] at hz
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ' A, Module.End.mul_apply,
      pow_succ' B, Module.End.mul_apply]
    exact H.top hz (ih hz)

end PairDerivative
end Langlands.Endoscopy.ECR
