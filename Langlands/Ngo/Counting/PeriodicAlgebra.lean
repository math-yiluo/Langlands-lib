import Langlands.Ngo.Counting.ScalarFrobenius
import Mathlib.RingTheory.Finiteness.Descent

/-! # Descent of a locally periodic algebra -/

noncomputable section
set_option autoImplicit false

open Function TensorProduct

namespace Langlands.Ngo.Counting.PeriodicFrobenius

universe u v

variable {k : Type u} [Field k] [Fintype k] {Ω : Type u} [Field Ω] [Algebra k Ω]
  {B : Type v} [CommRing B] [Algebra Ω B] [Algebra k B] [IsScalarTower k Ω B]
  {T : B →+* B} (h : PeriodicFrobenius k Ω T.toAddMonoidHom)

omit [Algebra k Ω] [Algebra k B] [IsScalarTower k Ω B] in
include h in
theorem map_scalar (a : Ω) : T (algebraMap Ω B a) = algebraMap Ω B (a ^ Fintype.card k) := by
  have ht : T (a • (1 : B)) = a ^ Nat.card k • T 1 := h.semilinear a 1
  simpa only [Algebra.smul_def, map_one, mul_one, Nat.card_eq_fintype_card] using ht

/-- The subalgebra fixed by the semilinear homomorphism. -/
def fixedAlgebra : Subalgebra k B where
  carrier := {x | T x = x}
  mul_mem' {x y} hx hy := (map_mul T x y).trans (congrArg₂ (· * ·) hx hy)
  add_mem' {x y} hx hy := (map_add T x y).trans (congrArg₂ (· + ·) hx hy)
  algebraMap_mem' a := by
    change T (algebraMap k B a) = algebraMap k B a
    rw [IsScalarTower.algebraMap_apply k Ω B, h.map_scalar, ← map_pow, FiniteField.pow_card]

/-- Multiplication of scalars and fixed elements. -/
def fixedLift : (Ω ⊗[k] h.fixedAlgebra) →ₐ[Ω] B :=
  Algebra.TensorProduct.lift (Algebra.ofId Ω B) h.fixedAlgebra.val (fun _ _ => .all _ _)

@[simp] theorem fixedLift_tmul (a : Ω) (x : h.fixedAlgebra) :
    h.fixedLift (a ⊗ₜ[k] x) = a • x.val := by
  rw [Algebra.smul_def]
  rfl

variable [Algebra.IsAlgebraic k Ω]

theorem fixedLift_frob (z : Ω ⊗[k] h.fixedAlgebra) :
    h.fixedLift (scalarFrob k Ω h.fixedAlgebra z) = T (h.fixedLift z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [scalarFrob_tmul, fixedLift_tmul, fixedLift_tmul, Algebra.smul_def, Algebra.smul_def,
      map_mul, h.map_scalar, show T x.val = x.val from x.property]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [IsAlgClosed Ω]

omit [Algebra.IsAlgebraic k Ω] in
theorem fixedLift_surjective : Surjective h.fixedLift := by
  change Surjective h.fixedLift.toLinearMap
  rw [← LinearMap.range_eq_top, eq_top_iff, ← h.span_fixed]
  apply Submodule.span_le.mpr
  intro x hx
  refine ⟨(1 : Ω) ⊗ₜ[k] (⟨x, hx⟩ : h.fixedAlgebra), ?_⟩
  exact (h.fixedLift_tmul _ _).trans (one_smul Ω x)

theorem fixedLift_injective : Injective h.fixedLift := by
  change Injective h.fixedLift.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hs : ∀ x ∈ RingHom.ker h.fixedLift.toRingHom,
      scalarFrob k Ω h.fixedAlgebra x ∈ RingHom.ker h.fixedLift.toRingHom := by
    intro x hx
    change h.fixedLift x = 0 at hx
    change h.fixedLift _ = 0
    rw [h.fixedLift_frob, hx, map_zero]
  obtain ⟨x, hx, hx0⟩ := exists_tmul_mem_of_stable k _ hn hs
  change h.fixedLift ((1 : Ω) ⊗ₜ[k] x) = 0 at hx0
  rw [fixedLift_tmul, one_smul] at hx0
  exact hx (Subtype.ext hx0)

/-- The scalar extension of the fixed algebra recovers the original algebra. -/
def fixedEquiv : (Ω ⊗[k] h.fixedAlgebra) ≃ₐ[Ω] B :=
  AlgEquiv.ofBijective h.fixedLift ⟨h.fixedLift_injective, h.fixedLift_surjective⟩

theorem fixedAlgebra_finiteType [Algebra.FiniteType Ω B] : Algebra.FiniteType k h.fixedAlgebra := by
  have : Algebra.FiniteType Ω (Ω ⊗[k] h.fixedAlgebra) :=
    Algebra.FiniteType.of_surjective h.fixedEquiv.symm.toAlgHom h.fixedEquiv.symm.surjective
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat Ω

theorem fixedBaseChange_isDomain [IsDomain B] : IsDomain (Ω ⊗[k] h.fixedAlgebra) :=
  h.fixedEquiv.toRingEquiv.isDomain_iff.mpr inferInstance

omit [IsAlgClosed Ω] in
theorem fixedLift_frob_pow (n : ℕ) (z : Ω ⊗[k] h.fixedAlgebra) :
    h.fixedLift ((scalarFrob k Ω h.fixedAlgebra ^ n) z) = (T ^ n) (h.fixedLift z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, h.fixedLift_frob, ih, pow_succ' T]
    rfl

/-- A point of the descended algebra with values fixed by the `n`-th power
of Frobenius gives an equivariant geometric point. -/
theorem exists_equivariant_point (n : ℕ) (x : h.fixedAlgebra →ₐ[k] Ω)
    (hx : ∀ b, x b ^ (Fintype.card k ^ n) = x b) :
    ∃ y : B →ₐ[Ω] Ω, ∀ b, y ((T ^ n) b) = y b ^ (Fintype.card k ^ n) := by
  let f := Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) x (fun _ _ => Commute.all _ _)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k Ω
  have he (a : Ω) : (σ ^ n) a = a ^ (Fintype.card k ^ n) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hf (z : Ω ⊗[k] h.fixedAlgebra) :
      f ((scalarFrob k Ω h.fixedAlgebra ^ n) z) = (σ ^ n) (f z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [scalarFrob_pow_tmul, he]
      change a ^ (Fintype.card k ^ n) * x b = (a * x b) ^ (Fintype.card k ^ n)
      rw [mul_pow, hx]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  refine ⟨f.comp h.fixedEquiv.symm.toAlgHom, fun b => ?_⟩
  obtain ⟨z, rfl⟩ := h.fixedLift_surjective b
  rw [← h.fixedLift_frob_pow]
  change f (h.fixedEquiv.symm (h.fixedEquiv _)) =
    f (h.fixedEquiv.symm (h.fixedEquiv z)) ^ (Fintype.card k ^ n)
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hf, he]

end Langlands.Ngo.Counting.PeriodicFrobenius
