import Langlands.Algebra.KaehlerExteriorProduct
import Langlands.AlgebraicGeometry.AffineCechDeRhamH2

/-! # The first three exterior differentials on a relative affine algebra -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

open KaehlerDifferential Langlands.Algebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Write the differentials in degrees zero, one and two uniformly on the
homogeneous pieces of the exterior algebra. -/
def dExterior (n : ℕ) (hn : n ≤ 2) : ExteriorForms R A n →ₗ[R] ExteriorForms R A (n + 1) := by
  match n with
  | 0 =>
    exact ((exteriorPower.oneEquiv A Ω[A⁄R]).symm.toLinearMap.restrictScalars R).comp
      ((dZero R A).comp ((exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap.restrictScalars R))
  | 1 => exact (dOne R A).comp ((exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap.restrictScalars R)
  | 2 => exact dTwo R A
  | n + 3 => omega

/-- The exterior monomial of derivatives of a tuple of functions. -/
abbrev differentialMonomial (n : ℕ) (v : Fin n → A) : ExteriorForms R A n :=
  exteriorPower.ιMulti A n (fun i => D R A (v i))

private lemma coe_oneEquiv (x : Ω[A⁄R]) :
    ((exteriorPower.oneEquiv A Ω[A⁄R]).symm x : ExteriorAlgebra A Ω[A⁄R]) =
      ExteriorAlgebra.ι A x := by
  change ExteriorAlgebra.ιMulti A 1 (fun _ => x) = _
  simp

private lemma differentialMonomial_two (v : Fin 2 → A) :
    differentialMonomial R A 2 v = wedge (D R A (v 0)) (D R A (v 1)) := by
  congr 1

/-- On `a₀ da₁ ∧ ⋯ ∧ daₙ`, the degree-`n` differential differentiates `a₀`
and puts its derivative before the monomial. -/
lemma coe_dExterior_smul_monomial (n : ℕ) (hn : n ≤ 2) (a : A) (v : Fin n → A) :
    (dExterior R A n hn (a • differentialMonomial R A n v) : ExteriorAlgebra A Ω[A⁄R]) =
      ExteriorAlgebra.ι A (D R A a) *
        ExteriorAlgebra.ιMulti A n (fun i => D R A (v i)) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · change ((exteriorPower.oneEquiv A Ω[A⁄R]).symm
      (D R A (exteriorPower.zeroEquiv A Ω[A⁄R] (a • differentialMonomial R A 0 v))) :
        ExteriorAlgebra A Ω[A⁄R]) = _
    simp [coe_oneEquiv]
  · change (dOne R A (exteriorPower.oneEquiv A Ω[A⁄R]
      (a • differentialMonomial R A 1 v)) : ExteriorAlgebra A Ω[A⁄R]) = _
    rw [map_smul, exteriorPower.oneEquiv_ιMulti, dOne_smul_d]
    change ExteriorAlgebra.ιMulti A 2 ![D R A a, D R A (v 0)] =
      ExteriorAlgebra.ι A (D R A a) * ExteriorAlgebra.ιMulti A 1 (fun i => D R A (v i))
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    congr 2
    funext i
    fin_cases i
    rfl
  · rw [differentialMonomial_two]
    change (dTwo R A (a • wedge (D R A (v 0)) (D R A (v 1))) : ExteriorAlgebra A Ω[A⁄R]) = _
    rw [dTwo_smul_wedge_d]
    change ExteriorAlgebra.ιMulti A 3 ![D R A a, D R A (v 0), D R A (v 1)] = _
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    congr 2
    funext i
    fin_cases i <;> rfl

/-- The differential adds the derivative of the coefficient in the first slot. -/
lemma dExterior_smul_monomial (n : ℕ) (hn : n ≤ 2) (a : A) (v : Fin n → A) :
    dExterior R A n hn (a • differentialMonomial R A n v) =
      differentialMonomial R A (n + 1) (Fin.cons a v) := by
  apply Subtype.ext
  rw [coe_dExterior_smul_monomial]
  simp only [differentialMonomial, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail, Function.comp_def,
    Fin.cons_succ]

private lemma differentialMonomial_span (n : ℕ) :
    Submodule.span A (Set.range (differentialMonomial R A n)) = ⊤ := by
  have h := exteriorPower.ιMulti_span_of_span A n Ω[A⁄R]
    (KaehlerDifferential.span_range_derivation R A)
  convert h using 2
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i => D R A (v i), ?_, rfl⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    choose v hv using fun i => hf (Set.mem_range_self i)
    exact ⟨v, congrArg (exteriorPower.ιMulti A n) (funext hv)⟩

/-- Scaled differential monomials generate the exterior forms over the
base ring. -/
lemma scaledDifferentialMonomial_span (n : ℕ) :
    Submodule.span R (Set.range (fun p : A × (Fin n → A) =>
      p.1 • differentialMonomial R A n p.2)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : x ∈ Submodule.span A (Set.range (differentialMonomial R A n)) := by
    rw [differentialMonomial_span]
    trivial
  let S := Submodule.span R (Set.range (fun p : A × (Fin n → A) =>
    p.1 • differentialMonomial R A n p.2))
  suffices ∀ a : A, a • x ∈ S by simpa only [one_smul] using this 1
  refine Submodule.span_induction
    (p := fun y _ => ∀ a : A, a • y ∈ S) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩ a
    exact Submodule.subset_span ⟨(a, v), rfl⟩
  · intro a
    rw [smul_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy a
    rw [smul_add]
    exact S.add_mem (hx a) (hy a)
  · intro a x _ hx b
    simpa only [smul_smul] using hx (b * a)

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
