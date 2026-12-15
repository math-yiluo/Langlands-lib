import Langlands.Endoscopy.Real.BoundedExtensionTwistStatement
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # The unique character comparing two bounded extensions -/

open SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w

/-- Two bounded extensions of the same irreducible unitary action differ by a
unique character of the acting group. -/
theorem boundedExtensionTwist : BoundedExtensionTwistStatement.{u,v,w} := by
  intro G _ _ A _ φ π hi hu P Q hp hq
  let : Nontrivial π.Space := hi.1
  have hP (g : G) : P (inl g) = π.action g := DFunLike.congr_fun hp g
  have hQ (g : G) : Q (inl g) = π.action g := DFunLike.congr_fun hq g
  have scalar (a : A) : ∃ c : ℂ, Q (inr a) = c • P (inr a) := by
    have comm (g : G) : Commute (P (inr a⁻¹) * Q (inr a)) (π.action g) := by
      have move : (inr a * inl g : G ⋊[φ] A) = inl (φ a g) * inr a := by
        rw [inl_aut, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      have back : (inr a⁻¹ * inl (φ a g) : G ⋊[φ] A) = inl g * inr a⁻¹ := by
        rw [inl_aut, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      show P (inr a⁻¹) * Q (inr a) * π.action g = π.action g * (P (inr a⁻¹) * Q (inr a))
      rw [mul_assoc, ← hQ, ← map_mul, move, map_mul Q, hQ, ← hP, ← mul_assoc,
        ← map_mul, back, map_mul P, hP, mul_assoc, hQ]
    obtain ⟨c, hc⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute
      π.action hu hi _ comm
    refine ⟨c, ?_⟩
    change P (inr a⁻¹) * Q (inr a) = c • (1 : π.Space →L[ℂ] π.Space) at hc
    calc
      Q (inr a) = P (inr a) * (P (inr a⁻¹) * Q (inr a)) := by
        rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]
      _ = c • P (inr a) := by rw [hc, mul_smul_comm, mul_one]
  choose c hc using scalar
  have cancel (a : A) {z w : ℂ} : z • P (inr a) = w • P (inr a) → z = w :=
    fun h => smul_left_injective ℂ (show P (inr a) ≠ 0 from
      (P.toHomUnits (inr a)).ne_zero) h
  let χ : A →* ℂ := {
    toFun := c
    map_one' := by
      apply cancel 1
      rw [← hc, map_one, map_one, map_one, one_smul]
    map_mul' := by
      intro a b
      apply cancel (a * b)
      rw [← hc, map_mul, map_mul Q, map_mul P, hc a, hc b, smul_mul_smul_comm]
  }
  refine ⟨χ.toHomUnits, ?_, ?_⟩
  · intro p x
    have eq : Q p = c p.right • P p := by
      calc
        Q p = Q (inl p.left) * Q (inr p.right) := by rw [← map_mul, inl_left_mul_inr_right]
        _ = c p.right • P p := by
          rw [hc, hQ, ← hP, mul_smul_comm, ← map_mul, inl_left_mul_inr_right]
    rw [eq]
    rfl
  · intro ψ hψ
    apply MonoidHom.ext
    intro a
    apply Units.ext
    apply cancel a
    change (ψ a : ℂ) • P (inr a) = c a • P (inr a)
    rw [← hc]
    exact ContinuousLinearMap.ext fun x => (hψ (inr a) x).symm

end Langlands.Endoscopy.Real
