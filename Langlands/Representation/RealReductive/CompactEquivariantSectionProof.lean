import Langlands.Representation.RealReductive.CompactEquivariantSectionStatement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Proof of compact equivariant lifting -/

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory
open scoped Matrix

set_option autoImplicit false

universe v w w'

theorem compactEquivariantSection : CompactEquivariantSectionStatement.{v, w, w'} := by
  intro G _ _ _ V Q K _ _ _ μ _ _ p s hs hp
  let F (k : K) (x : Q.Space) := V.action (k : G) (s (Q.action ((k : G)⁻¹) x))
  have hInt (x : Q.Space) : Integrable (fun k : K => F k x) μ := by
    have hCont : Continuous (fun k : K => F k x) :=
      V.continuous_action.comp (continuous_subtype_val.prodMk (s.continuous.comp
        (Q.continuous_action.comp (continuous_subtype_val.inv.prodMk continuous_const))))
    exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let t : Q.Space →ₗ[ℂ] V.Space := {
    toFun := fun x => ∫ k, F k x ∂μ
    map_add' := fun x y => by
      simp only [F, map_add]
      exact integral_add (hInt x) (hInt y)
    map_smul' := fun c x => by
      simp only [F, map_smul, RingHom.id_apply]
      exact integral_smul c _ }
  have hSection (y : Q.Space) : p (t y) = y := by
    change p (∫ k, F k y ∂μ) = y
    rw [← p.integral_comp_comm (hInt y)]
    have hConst (k : K) : p (F k y) = y := by
      change p (V.action (k : G) (s (Q.action ((k : G)⁻¹) y))) = y
      rw [hp, hs, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp [hConst]
  have hEquiv (k : K) (y : Q.Space) : t (Q.action (k : G) y) = V.action (k : G) (t y) := by
    have hInv : Q.action ((k : G)⁻¹) (Q.action (k : G) y) = y := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        inv_mul_cancel, map_one, one_apply_eq_self]
    change (∫ l, F l (Q.action (k : G) y) ∂μ) = V.action (k : G) (∫ l, F l y ∂μ)
    rw [← (V.action (k : G)).integral_comp_comm (hInt y),
      ← integral_mul_left_eq_self (fun l : K => F l (Q.action (k : G) y)) k]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun l => by
      simp only [F, Subgroup.coe_mul, mul_inv_rev, map_mul, mul_apply_eq_comp, hInv]
  refine ⟨t, hSection, hEquiv, fun hadm d τ hτ => ?_⟩
  have : FiniteDimensional ℂ (intertwiners V.action K d τ) := hadm d τ hτ
  let lift : intertwiners Q.action K d τ →ₗ[ℂ] intertwiners V.action K d τ := {
    toFun := fun T => ⟨t.comp T.val, fun k y => by
      change t (T.val (τ k *ᵥ y)) = V.action (k : G) (t (T.val y))
      rw [T.property k y, hEquiv]⟩
    map_add' := fun T S => by
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      exact map_add t (T.val y) (S.val y)
    map_smul' := fun c T => by
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      exact map_smul t c (T.val y) }
  exact FiniteDimensional.of_injective lift fun T S h => by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have hEval := congrArg (fun A : intertwiners V.action K d τ => p (A.val y)) h
    exact (hSection (T.val y)).symm.trans (hEval.trans (hSection (S.val y)))

end Langlands.RealReductive
