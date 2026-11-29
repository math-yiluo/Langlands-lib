import Langlands.Shimura.Unitary.Involution
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Algebras with an involution exchanging two central idempotents -/

noncomputable section

open Module

namespace Langlands.CentralSimple.UnitarySplitExchange

open Langlands.Shimura

variable {K C D : Type*} [Field K] [Ring C] [Algebra K C] [Ring D] [Algebra K D]

/-- The map `x ↦ op (p (t x))`, a homomorphism to the opposite algebra. -/
def opPart (t : AlgebraInvolution K C) (p : C →ₐ[K] D) : C →ₐ[K] Dᵐᵒᵖ where
  toFun x := MulOpposite.op (p (t x))
  map_one' := by simp
  map_mul' x y := by
    rw [t.apply_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' k := by
    rw [t.apply_algebraMap, AlgHom.commutes]
    rfl

@[simp] theorem opPart_apply (t : AlgebraInvolution K C) (p : C →ₐ[K] D) (x : C) :
    opPart t p x = MulOpposite.op (p (t x)) := rfl

/-- The map `x ↦ (p x, op (p (t x)))`. -/
def splitMap (t : AlgebraInvolution K C) (p : C →ₐ[K] D) : C →ₐ[K] D × Dᵐᵒᵖ :=
  p.prod (opPart t p)

@[simp] theorem splitMap_apply (t : AlgebraInvolution K C) (p : C →ₐ[K] D) (x : C) :
    splitMap t p x = (p x, MulOpposite.op (p (t x))) := rfl

/-- The exchange of the two factors of `D × Dᵐᵒᵖ`. -/
def swapOp (z : D × Dᵐᵒᵖ) : D × Dᵐᵒᵖ := (MulOpposite.unop z.2, MulOpposite.op z.1)

theorem splitMap_involution (t : AlgebraInvolution K C) (p : C →ₐ[K] D) (x : C) :
    splitMap t p (t x) = swapOp (splitMap t p x) := by
  simp [swapOp]

/-- The map `x ↦ (p x, op (p (t x)))` is bijective when `p` is surjective, kills the
complement `1 - e` of a central idempotent exchanged with it by `t`, and `C` has twice the
dimension of `D`. -/
theorem splitMap_bijective [FiniteDimensional K C] [FiniteDimensional K D]
    (t : AlgebraInvolution K C) (p : C →ₐ[K] D) (e : C)
    (hte : t e = 1 - e) (hp : Function.Surjective p) (hpe : p e = 1)
    (hdim : finrank K C = 2 * finrank K D) : Function.Bijective (splitMap t p) := by
  have hsurj : Function.Surjective (splitMap t p) := by
    rintro ⟨a, b⟩
    obtain ⟨y, rfl⟩ := hp a
    obtain ⟨z, hz⟩ := hp (MulOpposite.unop b)
    have hp1e : p (1 - e) = 0 := by rw [map_sub, map_one, hpe, sub_self]
    have hte' : t (1 - e) = e := by
      rw [show t (1 - e) = t 1 - t e from t.linear.map_sub 1 e, t.apply_one, hte, sub_sub_cancel]
    refine ⟨e * y + (1 - e) * t z, ?_⟩
    simp only [splitMap_apply, Prod.mk.injEq]
    constructor
    · rw [map_add, map_mul, map_mul, hpe, hp1e, one_mul, zero_mul, add_zero]
    · rw [t.apply_add, t.apply_mul, t.apply_mul, t.apply_apply, hte, hte', map_add, map_mul,
        map_mul, hp1e, hpe, mul_zero, mul_one, zero_add, hz, MulOpposite.op_unop]
  refine ⟨?_, hsurj⟩
  have hfin : finrank K C = finrank K (D × Dᵐᵒᵖ) := by
    rw [Module.finrank_prod, hdim, (MulOpposite.opLinearEquiv K : D ≃ₗ[K] Dᵐᵒᵖ).finrank_eq.symm]
    ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (splitMap t p).toLinearMap)).2 hsurj

variable {C' : Type*} [Ring C'] [Algebra K C']

/-- Two algebras with exchange involutions mapping onto the same algebra `D` in this way are
isomorphic as algebras with involution. -/
theorem exists_exchange_equiv (t : AlgebraInvolution K C) (t' : AlgebraInvolution K C')
    (p : C →ₐ[K] D) (p' : C' →ₐ[K] D) (h : Function.Bijective (splitMap t p))
    (h' : Function.Bijective (splitMap t' p')) :
    ∃ Ψ : C' ≃ₐ[K] C, (∀ x, Ψ (t' x) = t (Ψ x)) ∧
      ∀ x y, p' x = p y → p' (t' x) = p (t y) → Ψ x = y := by
  let φ := AlgEquiv.ofBijective (splitMap t p) h
  let φ' := AlgEquiv.ofBijective (splitMap t' p') h'
  refine ⟨φ'.trans φ.symm, fun x => ?_, fun x y hx htx => ?_⟩
  · apply φ.injective
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change splitMap t' p' (t' x) = splitMap t p (t (φ.symm (φ' x)))
    rw [splitMap_involution, splitMap_involution]
    congr 1
    change φ' x = φ (φ.symm (φ' x))
    rw [AlgEquiv.apply_symm_apply]
  · apply φ.injective
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change splitMap t' p' x = splitMap t p y
    simp only [splitMap_apply, hx, htx]

end Langlands.CentralSimple.UnitarySplitExchange
