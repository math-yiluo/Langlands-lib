import Langlands.Endoscopy.Real.RealEllipticDualStatement

/-! # Sign and weight coordinates for dual Weil classes of the twisted elliptic torus -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil

namespace EllipticWeil

/-- A nonzero difference of weights takes the value `-1` at a suitable norm. -/
private theorem weight_unique {a b : ℤ}
    (h : ∀ z : ComplexWeil, (z / star z) ^ a = (z / star z) ^ b) : a = b := by
  by_contra hab
  have hn : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  let t := Real.pi / ((a - b : ℤ) : ℝ)
  obtain ⟨z, hz⟩ := ellipticNorm_surjective 0 (fun _ => Circle.exp t)
  have he : Circle.exp t ^ a = Circle.exp t ^ b := by
    have ht : Circle.toUnits (Circle.exp t) = z none / star (z none) := by
      rw [← show ellipticNorm z none = Circle.exp t from congrFun hz none]
      exact Units.ext rfl
    have hp := h (z none)
    rw [← ht, ← map_zpow Circle.toUnits, ← map_zpow Circle.toUnits] at hp
    exact Circle.ext (congrArg Units.val hp)
  have hone : Circle.exp t ^ (a - b) = 1 := by rw [zpow_sub, he, mul_inv_cancel]
  rw [← Circle.exp_intCast_mul, show ((a - b : ℤ) : ℝ) * t = Real.pi from
    mul_div_cancel₀ _ hn] at hone
  exact Circle.exp_pi_ne_one hone

private theorem normalClass_injective (m : ℕ) : Function.Injective (normalClass m) := by
  intro d e h
  have he := normalized_unique (normal m d) (normal m e) (angular_j d.2) (angular_j e.2) h
  refine Prod.ext (ellipticSigns_injective m (congrArg (fun p : cycles m => p.val.2) he))
    (Multiplicative.toAdd.injective ?_)
  funext i
  apply weight_unique
  intro z
  rw [← angular_complex, ← angular_complex]
  exact congrArg (fun p : cycles m => p.val.1 (ofComplex z) (some i)) he

private theorem normalClass_surjective (m : ℕ) : Function.Surjective (normalClass m) := by
  intro x
  refine QuotientGroup.induction_on x fun p => ?_
  obtain ⟨q, hpq, hj⟩ := normalize p
  obtain ⟨s, hs, _⟩ := normalized_signs q hj
  choose k hk using fun i : Fin m => restriction_weight q (some i)
  let n := Multiplicative.ofAdd k
  have hc (z : ComplexWeil) : angular n (ofComplex z) = q.val.1 (ofComplex z) := by
    funext i
    cases i with
    | none => exact (last_complex q z).symm
    | some i => exact (angular_complex n z i).trans (hk i z).symm
  refine ⟨(s, n), Eq.trans ?_ hpq.symm⟩
  apply congrArg (classOf m)
  refine Subtype.ext (Prod.ext ?_ hs)
  change angular n = q.val.1
  funext w
  obtain ⟨z, rfl | rfl⟩ := CompactBinary.cases_weil w
  · exact hc z
  · rw [angular_mul, q.property.2.1, hc, angular_j, hj]

end EllipticWeil

/-- Every dual Weil class has a unique sign vector and tuple of fixed weights. -/
theorem realEllipticDual : RealEllipticDualStatement :=
  fun m => ⟨EllipticWeil.normalClass_injective m, EllipticWeil.normalClass_surjective m⟩

end Langlands.Endoscopy.Real
