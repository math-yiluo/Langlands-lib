import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Determinant

/-! # Invertible comparisons from spanning fixed vectors -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

open MvPolynomial

set_option autoImplicit false

variable {K H E F : Type} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {n : ℕ} {ι : Type}

/-- The determinant polynomial for linear combinations of a finite family
of comparisons written in fixed coordinates. -/
def comparisonDet [Fintype ι] [DecidableEq ι] (A : Fin n → Matrix ι ι K) :
    MvPolynomial (Fin n) K :=
  (Matrix.of fun i j => ∑ l, X l * C (A l i j)).det

omit [CharZero K] in
theorem eval_comparisonDet [Fintype ι] [DecidableEq ι] (A : Fin n → Matrix ι ι K) (x : Fin n → K) :
    eval x (comparisonDet A) = (∑ l, x l • A l).det := by
  rw [comparisonDet, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.sum_apply]

private theorem natural_det [Fintype ι] [DecidableEq ι] (A : Fin n → Matrix ι ι K)
    (x : Fin n → K) (hx : (∑ l, x l • A l).det ≠ 0) :
    ∃ c : Fin n → ℕ, (∑ l, (c l : K) • A l).det ≠ 0 := by
  by_contra! h
  have hz : comparisonDet A = 0 := by
    apply funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro y hy
    choose c hc using fun i => hy i (Set.mem_univ _)
    rw [eval_comparisonDet, map_zero, ← show (fun i => (c i : K)) = y from funext hc]
    exact h c
  apply hx
  rw [← eval_comparisonDet, hz, map_zero]

/-- If the additive operator has spanning fixed vectors, and some parameter
induces a bijective comparison, a fixed parameter also does so. -/
theorem exists_fixed_bijective [FiniteDimensional K E] (T : H →+ H)
    (hT : Submodule.span K {x : H | T x = x} = ⊤)
    (f : H →ₗ[K] (E →ₗ[K] F)) (a : H) (ha : Function.Bijective (f a)) :
    ∃ b, T b = b ∧ Function.Bijective (f b) := by
  classical
  let e := LinearEquiv.ofBijective (f a) ha
  let g : H →ₗ[K] Module.End K E := (LinearMap.compRight K e.symm.toLinearMap).comp f
  have hga : g a = 1 := by
    ext x
    exact e.symm_apply_apply x
  let v := Module.finBasis K E
  let m := (LinearMap.toMatrix v v).toLinearMap.comp g
  obtain ⟨n, x, u, hu⟩ := Submodule.mem_span_set'.mp
    (show a ∈ Submodule.span K {x : H | T x = x} by rw [hT]; trivial)
  let A := fun i => m (u i).val
  have he (y : Fin n → K) : (∑ i, y i • A i).det = (g (∑ i, y i • (u i).val)).det := by
    rw [← LinearMap.det_toMatrix v]
    change _ = (m (∑ i, y i • (u i).val)).det
    simp only [map_sum, map_smul, A]
  obtain ⟨c, hc⟩ := natural_det A x (by rw [he, hu, hga, map_one]; exact one_ne_zero)
  let b := ∑ i, (c i : K) • (u i).val
  refine ⟨b, ?_, ?_⟩
  · simp only [b, Nat.cast_smul_eq_nsmul, map_sum, map_nsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (u i).property
  · have hb : Function.Bijective (g b) := by
      rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rwa [he] at hc
    have heq : f b = e.toLinearMap.comp (g b) := by
      ext x
      exact (e.apply_symm_apply (f b x)).symm
    rw [heq]
    exact e.bijective.comp hb

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
