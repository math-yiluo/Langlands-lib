import Langlands.Endoscopy.Real.RealEllipticKernelStatement

/-! # Diagram coboundaries on the spin torus -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin Multiplicative

universe u

/-- A spin torus point is a diagram coboundary exactly when it is trivial
on the ordinary vector characters. -/
theorem realEllipticKernel : RealEllipticKernelStatement.{u} := by
  intro m _ C _ t
  have fixed_axis (i : Fin m) : diagram m (ofAdd (axis (some i))) = ofAdd (axis (some i)) := by
    have h : axis (some i) (twice none) = 0 := by
      change (twice (m := m) none).val (some i) = 0
      simp [twice_apply]
    rw [diagram_apply, h, zpow_zero, div_one]
  constructor
  · rintro ⟨d, hd⟩ i
    have h := DFunLike.congr_fun hd (ofAdd (axis (some i)))
    change t (ofAdd (axis (some i))) * d (diagram m (ofAdd (axis (some i)))) = _ at h
    rw [fixed_axis] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  · intro ht
    let z := t (ofAdd (halfSum m))
    let d : X m →* C := (zpowersHom C z⁻¹).comp (EllipticWord.pairing (generator (some 0)))
    have hd : d (ofAdd (axis none)) = z := by
      change (z⁻¹) ^ axis (m := m) none (generator (some 0)) = z
      simp [axis, generator, coroot, first, second]
    refine ⟨d, ?_⟩
    have basis (i : Half m) : (t * d.comp (diagram m).toMonoidHom) (ofAdd (coordinate i)) =
        d (ofAdd (coordinate i)) := by
      change t (ofAdd (coordinate i)) * d (diagram m (ofAdd (coordinate i))) = _
      cases i with
      | some i => rw [coordinate, fixed_axis, ht, one_mul]
      | none =>
        rw [coordinate, diagram_apply, halfSum_twice, zpow_one, map_div, hd]
        exact mul_div_cancel _ _
    apply MonoidHom.ext
    intro x
    rw [← ofAdd_toAdd x, ← weight_product x.toAdd, map_prod, map_prod]
    simp only [map_zpow, basis]

end Langlands.Endoscopy.Real
