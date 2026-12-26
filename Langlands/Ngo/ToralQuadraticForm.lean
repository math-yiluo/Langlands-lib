import Langlands.Algebra.SymmetricAlgebraJet
import Langlands.Ngo.ToralQuotient
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.BigOperators.Field

/-! # The quadratic polynomial of a bilinear form on toral points

Let `X` be a free abelian group of finite rank with basis `(b_i)`, `k` a field of characteristic
zero and `q` a bilinear form on the `k`-points `X →+ k` of the split toral Lie algebra. The
polynomial `quadratic b q = ∑_{i,j} (q(X_i, X_j) / 2) ⋅ b_i b_j` in `toralAlgebra k X`, where
`X_i` are the coordinate functions of the basis, takes the value `q(U, U) / 2` at the point `U`
(`algHom_quadratic`), its second-order coefficient is `q` itself when `q` is symmetric
(`secondCoeff_quadratic`), and it is Weyl invariant when `q` is
(`quadratic_mem_toralInvariants`). Polynomials over an infinite field are determined by their
values (`eq_of_forall_algHom`).
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.Ngo.ToralQuadraticForm

open Langlands.Algebra.SymmetricAlgebraJet

variable {k : Type*} [Field k] {X : Type*} [AddCommGroup X] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι ℤ X)

omit [Fintype ι] in
/-- The coordinate functions of a basis, with values in `k`. -/
def dual (i : ι) : X →+ k := (Int.castAddHom k).comp (b.coord i).toAddMonoidHom

omit [Fintype ι] in
theorem dual_apply (i : ι) (χ : X) : dual (k := k) b i χ = (b.repr χ i : k) := rfl

/-- Every point is the combination of the coordinate functions with its values on the basis. -/
theorem eq_sum_dual (U : X →+ k) : U = ∑ i, U (b i) • dual b i := by
  ext χ
  rw [AddMonoidHom.finsetSum_apply]
  conv_lhs => rw [← b.sum_repr χ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, AddMonoidHom.smul_apply, dual_apply, zsmul_eq_mul, smul_eq_mul, mul_comm]

variable (q : LinearMap.BilinForm k (X →+ k))

/-- The quadratic polynomial `∑_{i,j} (q(X_i, X_j) / 2) b_i b_j`. -/
def quadratic : toralAlgebra k X :=
  ∑ i, ∑ j, (q (dual b i) (dual b j) / 2) • (toralLinear k (b i) * toralLinear k (b j))

/-- `q(U, V) = ∑_{i,j} U(b_i) V(b_j) q(X_i, X_j)`. -/
theorem apply_eq_sum (U V : X →+ k) :
    q U V = ∑ i, ∑ j, U (b i) * V (b j) * q (dual b i) (dual b j) := by
  conv_lhs => rw [eq_sum_dual b U, eq_sum_dual b V]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The values of a point on the characters. -/
def toralPoint (φ : toralAlgebra k X →ₐ[k] k) : X →+ k where
  toFun χ := φ (toralLinear k χ)
  map_zero' := by simp [toralLinear]
  map_add' χ χ' := by simp [toralLinear, TensorProduct.tmul_add]

theorem toralPoint_apply (φ : toralAlgebra k X →ₐ[k] k) (χ : X) :
    toralPoint φ χ = φ (toralLinear k χ) := rfl

/-- The value of the quadratic polynomial at a point `U` is `q(U, U) / 2`. -/
theorem algHom_quadratic (φ : toralAlgebra k X →ₐ[k] k) :
    φ (quadratic b q) = q (toralPoint φ) (toralPoint φ) / 2 := by
  rw [apply_eq_sum b q, quadratic, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_mul, smul_eq_mul, toralPoint_apply, toralPoint_apply]
  ring

/-- **The second-order coefficient.** For a symmetric form `q`, the `ε₁ ε₂`-coefficient of the
quadratic polynomial at `ε₁ U + ε₂ V` is `q(U, V)`. -/
theorem secondCoeff_quadratic [CharZero k] (hq : q.IsSymm) (a c : k ⊗[ℤ] X →ₗ[k] k) {U V : X →+ k}
    (hU : ∀ χ, a (1 ⊗ₜ χ) = U χ) (hV : ∀ χ, c (1 ⊗ₜ χ) = V χ) :
    secondCoeff (quadratic b q) a c = q U V := by
  have hsym : q V U = q U V := hq.eq V U
  have h2 : q U V = (q U V + q V U) / 2 := by
    rw [hsym, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h2, apply_eq_sum b q U V, apply_eq_sum b q V U, ← Finset.sum_add_distrib, Finset.sum_div,
    quadratic, secondCoeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondCoeff_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [secondCoeff_smul, toralLinear, toralLinear, secondCoeff_ι_mul_ι, hU, hU, hV, hV,
    smul_eq_mul]
  ring

omit [Fintype ι] in
include b in
/-- Over an infinite field, a polynomial function on the toral Lie algebra is determined by its
values at the points. -/
theorem eq_of_forall_algHom [Infinite k] {f g : toralAlgebra k X}
    (h : ∀ φ : toralAlgebra k X →ₐ[k] k, φ f = φ g) : f = g := by
  let e := SymmetricAlgebra.equivMvPolynomial (Algebra.TensorProduct.basis k b)
  apply e.injective
  apply MvPolynomial.funext
  intro x
  have := h ((MvPolynomial.aeval x).comp e.toAlgHom)
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

/-- **Weyl invariance.** If `q` is invariant under the Weyl group of a root datum on `X`, its
quadratic polynomial is a Weyl invariant. -/
theorem quadratic_mem_toralInvariants [CharZero k] {J Y : Type*} [AddCommGroup Y]
    (P : RootDatum J X Y)
    (hW : ∀ w : P.weylGroup, ∀ U V : X →+ k,
      q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = q U V) :
    quadratic b q ∈ toralInvariants k P := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  intro w
  apply eq_of_forall_algHom b
  intro φ
  rw [← AlgHom.comp_apply, algHom_quadratic, algHom_quadratic]
  have hφ : toralPoint (φ.comp (toralAction k P w)) =
      (toralPoint φ).comp w.val.weightEquiv.toLinearMap.toAddMonoidHom := by
    ext χ
    change φ (toralMap k w.val.weightEquiv.toLinearMap (toralLinear k χ)) = _
    rw [toralMap_linear]
    rfl
  rw [hφ, hW]

end Langlands.Ngo.ToralQuadraticForm
