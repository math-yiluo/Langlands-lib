import Langlands.Algebra.SymmetricAlgebraHomogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Translation of polynomials on the Cartan dual -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.SymmetricGrading

namespace Langlands.Algebra.HarishChandra

variable {k : Type} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

local notation "S" => SymmetricAlgebra k M
local notation "ι" => SymmetricAlgebra.ι k M

/-- Pull back a symmetric polynomial by addition of a fixed linear form on the dual. -/
def symmetricTranslate (ν : M →ₗ[k] k) : S →ₐ[k] S :=
  SymmetricAlgebra.lift (ι + (Algebra.linearMap k S).comp ν)

@[simp]
theorem symmetricTranslate_ι (ν : M →ₗ[k] k) (h : M) :
    symmetricTranslate ν (ι h) = ι h + algebraMap k S (ν h) :=
  SymmetricAlgebra.lift_ι_apply _ _

@[simp]
theorem lift_symmetricTranslate (Λ ν : M →ₗ[k] k) (p : S) :
    SymmetricAlgebra.lift Λ (symmetricTranslate ν p) = SymmetricAlgebra.lift (Λ + ν) p := by
  have h : (SymmetricAlgebra.lift Λ).comp (symmetricTranslate ν) =
      SymmetricAlgebra.lift (Λ + ν) := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    simp
  exact AlgHom.congr_fun h p

/-- Evaluation at every element of the dual determines a symmetric polynomial over an
infinite field. -/
theorem symmetricPolynomial_ext [Infinite k] {p q : S}
    (h : ∀ Λ : M →ₗ[k] k, SymmetricAlgebra.lift Λ p = SymmetricAlgebra.lift Λ q) : p = q := by
  let b := Module.Free.chooseBasis k M
  let e := SymmetricAlgebra.equivMvPolynomial b
  apply e.injective
  apply MvPolynomial.funext
  intro v
  have he : (MvPolynomial.aeval v).comp e.toAlgHom = SymmetricAlgebra.lift (b.constr k v) := by
    apply SymmetricAlgebra.algHom_ext
    apply b.ext
    intro i
    simp [e]
  simpa only [MvPolynomial.aeval_eq_eval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using
    (AlgHom.congr_fun he p).trans ((h (b.constr k v)).trans (AlgHom.congr_fun he q).symm)

private theorem component_symmetricTranslate_prod (ν : M →ₗ[k] k) (l : List M)
    {n : ℕ} (hn : l.length ≤ n) :
    component k M n (symmetricTranslate ν ((l.map ι).prod)) =
      component k M n ((l.map ι).prod) := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hle : l.length ≤ n := Nat.le_of_succ_le_succ hn
      have ht : (degreePolynomial k M (symmetricTranslate ν ((l.map ι).prod))).coeff n =
          if l.length = n then (l.map ι).prod else 0 := by
        rw [← component_apply, ih hle, component_prod]
      have hz : (degreePolynomial k M (symmetricTranslate ν ((l.map ι).prod))).coeff
          (n + 1) = 0 := by
        rw [← component_apply, ih (Nat.le_succ_of_le hle), component_prod,
          ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hle))]
      rw [component_prod]
      simp only [List.map_cons, List.prod_cons, List.length_cons,
        Nat.succ.injEq, component_apply, map_mul, symmetricTranslate_ι, map_add,
        degreePolynomial_ι, AlgHom.commutes, Polynomial.algebraMap_apply,
        ← Polynomial.C_mul_X_eq_monomial, add_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ht, hz, mul_zero, add_zero]
      split_ifs <;> first | rfl | exact mul_zero _

variable {L : Type*} [LieRing L] [LieAlgebra k L]

/-- Translation preserves the homogeneous components in and above the degree bound
of a symmetric polynomial. -/
theorem component_symmetricTranslate_of_le {d n : ℕ} (ν : L →ₗ[k] k)
    {p : SymmetricAlgebra k L} (hp : p ∈ symmetricDegreeFiltration k L d) (hd : d ≤ n) :
    component k L n (symmetricTranslate ν p) = component k L n p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    exact component_symmetricTranslate_prod ν l (hl.trans hd)
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | smul c p _ hp => simp only [map_smul, hp]

theorem symmetricTranslate_mem_symmetricDegreeFiltration {d : ℕ} (ν : L →ₗ[k] k)
    {p : SymmetricAlgebra k L} (hp : p ∈ symmetricDegreeFiltration k L d) :
    symmetricTranslate ν p ∈ symmetricDegreeFiltration k L d := by
  rw [mem_symmetricDegreeFiltration_iff_components]
  intro n hn
  rw [component_symmetricTranslate_of_le ν hp hn.le]
  exact component_eq_zero_of_mem_symmetricDegreeFiltration k L hp hn

end Langlands.Algebra.HarishChandra
