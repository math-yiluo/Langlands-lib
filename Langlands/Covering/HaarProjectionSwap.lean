import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Prod

/-! # Exchanging the complementary parts of two Haar integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering

open MeasureTheory

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- The automorphism `(Y, Y') ↦ (P Y + (Y' - P Y'), P Y' + (Y - P Y))` of `V × V` exchanging the
complementary parts of the two coordinates, for an idempotent continuous additive endomorphism `P`.
-/
def projectionSwap (P : V →+ V) (hP : Continuous P) (hPP : ∀ x, P (P x) = P x) :
    (V × V) ≃ₜ+ (V × V) where
  toFun z := (P z.1 + (z.2 - P z.2), P z.2 + (z.1 - P z.1))
  invFun z := (P z.1 + (z.2 - P z.2), P z.2 + (z.1 - P z.1))
  left_inv z := by
    ext <;> simp [map_add, map_sub, hPP]
  right_inv z := by
    ext <;> simp [map_add, map_sub, hPP]
  map_add' z z' := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] in
theorem projectionSwap_symm (P : V →+ V) (hP : Continuous P) (hPP : ∀ x, P (P x) = P x) :
    (projectionSwap P hP hPP).symm = projectionSwap P hP hPP := rfl

/-- The projection swap preserves every Haar measure on `V × V`: being an involution, its Haar
character is an element of `ℝ≥0` of square `1`. -/
theorem map_projectionSwap (P : V →+ V) (hP : Continuous P) (hPP : ∀ x, P (P x) = P x)
    (m : Measure (V × V)) [m.IsAddHaarMeasure] :
    m.map (projectionSwap P hP hPP) = m := by
  have hinv := addEquivAddHaarChar_symm (φ := projectionSwap P hP hPP)
  rw [projectionSwap_symm] at hinv
  have hpos := addEquivAddHaarChar_pos (projectionSwap P hP hPP)
  have hone : addEquivAddHaarChar (projectionSwap P hP hPP) = 1 := by
    set c := addEquivAddHaarChar (projectionSwap P hP hPP)
    have hc : c * c = 1 := by
      calc c * c = c * c⁻¹ := by rw [← hinv]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    have h : (c : ℝ) * c = 1 := by exact_mod_cast hc
    have : (c : ℝ) = 1 := by nlinarith [c.coe_nonneg]
    exact_mod_cast this
  have := addEquivAddHaarChar_smul_map m (projectionSwap P hP hPP)
  rwa [hone, one_smul] at this

/-- **Exchange of complementary parts.** For an idempotent continuous additive endomorphism `P`
of `V` and a Haar measure `ν`, the product of `∫ a(P Y) b(Y - P Y) dν` and
`∫ a'(P Y) c(Y - P Y) dν` does not change when `b` and `c` are exchanged. The functions are
arbitrary: the integrals are Bochner integrals, and the identity holds whether or not the
integrands are integrable. -/
theorem integral_projection_mul_integral_projection_swap
    (ν : Measure V) [ν.IsAddHaarMeasure] (P : V →+ V) (hP : Continuous P)
    (hPP : ∀ x, P (P x) = P x) (a a' b c : V → ℂ) :
    (∫ Y, a (P Y) * b (Y - P Y) ∂ν) * (∫ Y, a' (P Y) * c (Y - P Y) ∂ν) =
      (∫ Y, a (P Y) * c (Y - P Y) ∂ν) * (∫ Y, a' (P Y) * b (Y - P Y) ∂ν) := by
  set σ := projectionSwap P hP hPP
  rw [← integral_prod_mul (μ := ν) (ν := ν), ← integral_prod_mul (μ := ν) (ν := ν)]
  have hmap : (ν.prod ν).map σ = ν.prod ν := map_projectionSwap P hP hPP _
  have hemb : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  conv_rhs => rw [← hmap, hemb.integral_map]
  congr 1
  ext z
  simp only [σ, projectionSwap, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    map_add, map_sub, hPP, sub_self, add_zero, add_sub_cancel_left]
  ring

end Langlands.Covering
