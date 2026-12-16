import Langlands.Ngo.Counting.TwistedClass

/-! # Torsion and character weights for twisted points -/

namespace Langlands.Ngo.Counting

open Langlands.GroupTheory Langlands.GroupoidCardinality

/-- The twist gives a torsion class on the groupoid, and evaluating any
extension of a torsion character gives the weight of this class. -/
theorem twistedClass : TwistedClassStatement := by
  intro P _ M _ σ τ he hperiod hstab
  have hσ (p : P) : twistClass σ (σ p) = twistClass σ p := by
    have h : twistClass σ (p * (σ p)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff (N := (twistChange σ).range) _).mpr ⟨p, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm
  have htors (x : TwistedPoint σ τ he) : IsOfFinOrder (twistClass σ x.twist) := by
    have steps (n : ℕ) : ∃ q : P, q • (τ : M → M)^[n] x.point = x.point ∧
        twistClass σ q = twistClass σ x.twist ^ n := by
      induction n with
      | zero => exact ⟨1, one_smul P x.point, by rw [map_one, pow_zero]⟩
      | succ n ih =>
        obtain ⟨q, hq, hc⟩ := ih
        refine ⟨x.twist * σ q, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', mul_smul, ← he, hq, x.fixed]
        · rw [map_mul, hσ, hc, pow_succ']
    obtain ⟨n, hn, hfix⟩ := hperiod x.point
    obtain ⟨q, hq, hc⟩ := steps n
    rw [hfix] at hq
    have ht := (twistClass σ).isOfFinOrder (hstab x.point q hq)
    rw [hc] at ht
    exact ht.of_pow hn.ne'
  let cl : Weight (TwistedGroupoid σ τ he) (CommGroup.torsion (TwistCoinvariants σ)) := {
    val := fun x => ⟨twistClass σ x.back.twist, htors x.back⟩
    invariant := by
      intro x y f
      apply Subtype.ext
      change twistClass σ x.back.twist = twistClass σ y.back.twist
      have ht : f.hom * x.back.twist * (σ f.hom)⁻¹ = y.back.twist :=
        congrArg TwistedPoint.twist f.map_val
      rw [← ht, map_mul, map_mul, map_inv, hσ, mul_comm (twistClass σ f.hom),
        mul_assoc, mul_inv_cancel, mul_one] }
  refine ⟨cl, fun _ => rfl, ?_⟩
  intro K _ κ χ hext
  refine ⟨fun p => congrArg χ (hσ p), ?_⟩
  unfold twistWeight classWeight
  congr 1
  funext x
  exact congrArg Units.val (hext (cl.val x))

end Langlands.Ngo.Counting
