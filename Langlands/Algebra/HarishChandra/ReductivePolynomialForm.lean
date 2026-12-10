import Langlands.Algebra.ReductiveCenterDerived
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! # Invariant forms for polynomials on a reductive Lie algebra -/

namespace Langlands.Algebra.HarishChandra

open LieAlgebra

noncomputable section

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [HasCentralRadical k L]

/-- In the center and derived-ideal decomposition, the Killing form of the
derived ideal can be combined with a symmetric form on the center. The center
projection annihilates brackets and distinguishes elements of the center. -/
theorem exists_invariantForm_and_centerProjection :
    ∃ (B : LinearMap.BilinForm k L) (τ : L →ₗ[k] center k L),
      B.Nondegenerate ∧ B.IsSymm ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
      (∀ x y : L, τ ⁅x, y⁆ = 0) ∧
      (∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0) := by
  classical
  let Z := center k L
  let D := derivedSeries k L 1
  have hr := HasCentralRadical.radical_eq_center (R := k) (L := L)
  let : IsKilling k (L ⧸ center k L) := isKilling_centerQuotient hr
  let : IsKilling k D := isKilling_derived_of_radical_eq_center hr
  let e : (Z × D) ≃ₗ⁅k⁆ L := centerProdDerivedEquiv
  let τ : L →ₗ[k] Z := (LinearMap.fst k Z D).comp e.symm.toLinearEquiv.toLinearMap
  let p : L →ₗ[k] D := (LinearMap.snd k Z D).comp e.symm.toLinearEquiv.toLinearMap
  let b := Module.finBasis k Z
  let β : LinearMap.BilinForm k L := ∑ i, ((b.coord i).comp τ).smulRight ((b.coord i).comp τ)
  let B := β + (killingForm k D).comp p p
  have hB (x y : L) : B x y = (∑ i, b.coord i (τ x) * b.coord i (τ y)) +
      killingForm k D (p x) (p y) := by
    simp [B, β, LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.BilinForm.comp_apply]
  have hτ (x y : L) : τ ⁅x, y⁆ = 0 := by
    change (e.symm ⁅x, y⁆).1 = 0
    rw [e.symm.map_lie]
    exact trivial_lie_zero Z Z _ _
  have hp (x y : L) : p ⁅x, y⁆ = ⁅p x, p y⁆ := by
    change (e.symm ⁅x, y⁆).2 = ⁅(e.symm x).2, (e.symm y).2⁆
    rw [e.symm.map_lie]
    rfl
  have hz (z : Z) (d : D) : τ (e (z, d)) = z := by
    change (e.symm (e (z, d))).1 = z
    rw [e.symm_apply_apply]
  have hd (z : Z) (d : D) : p (e (z, d)) = d := by
    change (e.symm (e (z, d))).2 = d
    rw [e.symm_apply_apply]
  have hsymm (x y : L) : B x y = B y x := by
    rw [hB, hB, LieModule.traceForm_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsep (x : L) (hx : ∀ y, B x y = 0) : x = 0 := by
    have hzx : τ x = 0 := by
      apply b.repr.injective
      ext i
      have h := hx (e (b i, 0))
      rw [hB, hz, hd, map_zero, add_zero, Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ hj
        simp [Module.Basis.coord_apply, hj.symm]
      · simp
    have hdx : p x = 0 := by
      apply (IsKilling.killingForm_nondegenerate (R := k) (L := D)).1
      intro d
      simpa [hB, hz, hd] using hx (e (0, d))
    apply e.symm.injective
    rw [map_zero]
    exact Prod.ext hzx hdx
  refine ⟨B, τ, ⟨hsep, fun x hx => hsep x fun y => (hsymm x y).trans (hx y)⟩,
    ⟨hsymm⟩, ?_, hτ, ?_⟩
  · intro x y z
    simp [hB, hτ, hp]
    exact LieModule.traceForm_apply_lie_apply k D D (p x) (p y) (p z)
  · intro x hx hzero
    let z : Z := ⟨x, fun y => by rw [← lie_skew, hx y, neg_zero]⟩
    have h : e (z, 0) = x := by
      change (z : L) + ((0 : D) : L) = x
      simp [z]
    have he := hz z 0
    rw [h, hzero] at he
    exact congrArg Subtype.val he.symm

end
end Langlands.Algebra.HarishChandra
