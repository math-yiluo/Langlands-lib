import Langlands.Algebra.AlternatingPolynomialDegree
import Langlands.Algebra.DirectionalPolynomialDerivative
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Quadratic polynomial operators and harmonic alternating products -/

open Function Module MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {K E ι κ τ : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Poly" => MvPolynomial ι K

/-- Contract the second polynomial derivative with the inverse bilinear form
using a basis and its bilinear dual. -/
noncomputable def bilinFormPolynomialLaplacian (coord : Basis ι K E)
    (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate) (b : Basis κ K E) (p : Poly) : Poly :=
  ∑ i, directionalPolynomialDerivative coord (B.dualBasis hB b i)
    (directionalPolynomialDerivative coord (b i) p)

omit [DecidableEq ι] in
private theorem bilinForm_dualBasis_apply_eq_coordinate {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate) (b : Basis σ K E)
    (i : σ) (v : E) :
    B (B.dualBasis hB b i) v = b.repr v i := by
  have := b.finiteDimensional_of_finite
  rw [LinearMap.BilinForm.dualBasis, Basis.map_apply,
    LinearMap.BilinForm.apply_toDual_symm_apply, Basis.coe_dualBasis, Basis.coord_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem bilinFormPolynomialLaplacian_basis_independent [Fintype τ] [DecidableEq τ]
    (coord : Basis ι K E) (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (b : Basis κ K E) (c : Basis τ K E) (p : Poly) :
    bilinFormPolynomialLaplacian coord B hB b p = bilinFormPolynomialLaplacian coord B hB c p := by
  let D := directionalPolynomialDerivative coord
  let db := B.dualBasis hB b
  let dc := B.dualBasis hB c
  change (∑ i, D (db i) (D (b i) p)) = ∑ j, D (dc j) (D (c j) p)
  have expand (u : E) :
      D u p = ∑ j, c.repr u j • D (c j) p := by
    nth_rw 1 [← c.sum_repr u]
    rw [map_sum]
    change (FunLike.coeAddMonoidHom (Derivation K Poly Poly) Poly Poly
      (∑ j, D (c.repr u j • c j))) p = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul]
      rfl
  have hdual (j : τ) : (∑ i, c.repr (b i) j • db i) = dc j := by
    have hcoord (i : κ) : db.repr (dc j) i = c.repr (b i) j := by
      exact (LinearMap.BilinForm.dualBasis_repr_apply hB b (dc j) i).trans
        (bilinForm_dualBasis_apply_eq_coordinate B hB c j (b i))
    simpa only [hcoord] using db.sum_repr (dc j)
  calc
    _ = ∑ i, ∑ j, c.repr (b i) j • D (db i) (D (c j) p) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [expand (b i), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (D (db i)).map_smul _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hdual j, map_sum]
      change _ = (FunLike.coeAddMonoidHom (Derivation K Poly Poly) Poly Poly
        (∑ i, D (c.repr (b i) j • db i))) (D (c j) p)
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul]
        rfl

/-- The quadratic polynomial Laplacian commutes with substitution by an isometry of the form. -/
theorem bilinFormPolynomialLaplacian_linearPolynomialPullback
    (coord : Basis ι K E) (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (b : Basis κ K E) (A : B.IsometryEquiv B) (p : Poly) :
    bilinFormPolynomialLaplacian coord B hB b (linearPolynomialPullback coord A.toLinearEquiv.toLinearMap p) =
      linearPolynomialPullback coord A.toLinearEquiv.toLinearMap
        (bilinFormPolynomialLaplacian coord B hB b p) := by
  let c := b.map A.toLinearEquiv
  let r := linearPolynomialPullback coord A.toLinearEquiv.toLinearMap
  have hdual : (B.dualBasis hB c : κ → E) = fun i ↦ A (B.dualBasis hB b i) := by
    apply (B.dualBasis_eq_iff hB c _).mpr
    intro i j
    change B (A (B.dualBasis hB b i)) (A (b j)) = _
    exact (A.map_app' (B.dualBasis hB b i) (b j)).trans (B.apply_dualBasis_left hB b i j)
  calc
    _ = r (bilinFormPolynomialLaplacian coord B hB c p) := by
      unfold bilinFormPolynomialLaplacian
      simp only [directionalPolynomialDerivative_linearPolynomialPullback, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun hdual i]
      rfl
    _ = _ := congrArg r (bilinFormPolynomialLaplacian_basis_independent coord B hB c b p)

omit [DecidableEq ι] in
theorem IsHomogeneous.bilinFormPolynomialLaplacian
    (coord : Basis ι K E) (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (b : Basis κ K E) {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) :
    (bilinFormPolynomialLaplacian coord B hB b p).IsHomogeneous (n - 1 - 1) :=
  IsHomogeneous.sum _ _ _ fun i _ ↦
    IsHomogeneous.directionalPolynomialDerivative coord (B.dualBasis hB b i)
      (IsHomogeneous.directionalPolynomialDerivative coord (b i) hp)

/-- A product of distinct linear hyperplane equations is harmonic for the
bilinear form if its reflection substitutions preserve the form and alternate the product. -/
theorem bilinFormPolynomialLaplacian_prod_eq_zero_of_isAlternating
    [Fintype τ] [CharZero K]
    (coord : Basis ι K E) (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (b : Basis κ K E) (l : τ → Poly) (A : τ → B.IsometryEquiv B)
    (hl : ∀ i, (l i).IsHomogeneous 1) (hdeg : ∀ i, (l i).totalDegree = 1)
    (hDistinct : Pairwise fun i j ↦ ¬ Associated (l i) (l j))
    (hfix : ∀ i j, l i ∣ linearPolynomialPullback coord (A i).toLinearEquiv.toLinearMap (X j) - X j)
    (hAlt : IsAlternatingUnderSubstitution
      (fun i ↦ linearPolynomialPullback coord (A i).toLinearEquiv.toLinearMap) (∏ i, l i)) :
    bilinFormPolynomialLaplacian coord B hB b (∏ i, l i) = 0 := by
  classical
  by_cases hτ : IsEmpty τ
  · simp [bilinFormPolynomialLaplacian]
  have : Nonempty τ := not_isEmpty_iff.mp hτ
  let p := ∏ i, l i
  let r (i : τ) := linearPolynomialPullback coord (A i).toLinearEquiv.toLinearMap
  change bilinFormPolynomialLaplacian coord B hB b p = 0
  apply eq_zero_of_totalDegree_lt_of_isAlternatingUnderSubstitution l r hdeg hDistinct hfix
  · intro i
    rw [← bilinFormPolynomialLaplacian_linearPolynomialPullback coord B hB b (A i)]
    rw [show r i p = -p from hAlt i]
    simp [bilinFormPolynomialLaplacian, Finset.sum_neg_distrib]
  · have hp : p.IsHomogeneous (Fintype.card τ) := by
      simpa [p] using
        (IsHomogeneous.prod Finset.univ l (fun _ ↦ (1 : ℕ)) (fun i _ ↦ hl i))
    have hd := (IsHomogeneous.bilinFormPolynomialLaplacian coord B hB b hp).totalDegree_le
    have hpos := Fintype.card_pos (α := τ)
    exact hd.trans_lt (by omega)

end Langlands.Algebra
