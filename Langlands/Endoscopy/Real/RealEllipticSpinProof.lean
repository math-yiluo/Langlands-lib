import Langlands.Endoscopy.Real.RealEllipticSpinStatement

/-! # The square-root description of points of the spin torus -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin Multiplicative

universe u

private theorem eval_square_halfSum {m : ℕ} [NeZero m] {C : Type u} [CommGroup C]
    (t : X m →* C) :
    t (ofAdd (halfSum m)) ^ 2 = ∏ i : Half m, t (ofAdd (axis i)) := by
  rw [← map_pow, square_halfSum, map_prod]

/-- Prescribing the vector coordinates and a square root of their product
specifies a unique point, with that root as the value on the half-spin weight. -/
theorem realEllipticSpin : RealEllipticSpinStatement.{u} := by
  intro m _ C _ a z
  constructor
  · intro hz
    let b : Half m → C
      | none => z
      | some i => a (some i)
    let t : X m →* C := {
      toFun := fun x => ∏ j, b j ^ x.toAdd (generator j)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, LinearMap.add_apply, zpow_add, Finset.prod_mul_distrib] }
    have ht (i : Half m) : t (ofAdd (coordinate i)) = b i := by
      change (∏ j, b j ^ coordinate i (generator j)) = b i
      rw [Finset.prod_eq_single i]
      · simp [coordinate_generator]
      · intro j _ hji
        simp [coordinate_generator, Ne.symm hji]
      · simp
    have hs : t (ofAdd (halfSum m)) = z := ht none
    have ha (i : Fin m) : t (ofAdd (axis (some i))) = a (some i) := ht (some i)
    refine ⟨t, ⟨?_, hs⟩, ?_⟩
    · rintro (_ | i)
      · have h := eval_square_halfSum t
        rw [hs, hz, Fintype.prod_option, Fintype.prod_option] at h
        simp only [ha] at h
        exact mul_right_cancel h.symm
      · exact ha i
    · rintro f ⟨hfa, hfs⟩
      have hf (i : Half m) : f (ofAdd (coordinate i)) = b i := by
        cases i with
        | none => exact hfs
        | some i => exact hfa (some i)
      apply MonoidHom.ext
      intro x
      calc
        f x = f (∏ i, ofAdd (coordinate i) ^ x.toAdd (generator i)) :=
          congrArg f (weight_product x.toAdd).symm
        _ = t x := by simp only [map_prod, map_zpow, hf]; rfl
  · rintro ⟨t, ⟨ha, hs⟩, _⟩
    simpa only [ha, hs] using eval_square_halfSum t

end Langlands.Endoscopy.Real
