import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Defs

/-!
# Traces of the summands of a product-of-fields representation
-/

noncomputable section

open Module

namespace Langlands.Algebra

section ScalarTrace

variable {k L V : Type*} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V] [FiniteDimensional L V]

/-- Trace of scalar multiplication on a vector space over a finite extension,
computed over the smaller field. -/
theorem trace_scalar_restrictScalars (a : L) :
    LinearMap.trace k V ((a • (LinearMap.id : Module.End L V)).restrictScalars k) =
      (Module.finrank L V : k) * _root_.Algebra.trace k L a := by
  let b := Module.finBasis k L
  let c := Module.finBasis L V
  have hentry (i : Fin (finrank k L)) (j : Fin (finrank L V)) :
      LinearMap.toMatrix (b.smulTower c) (b.smulTower c)
        ((a • (LinearMap.id : Module.End L V)).restrictScalars k) (i, j) (i, j) =
        _root_.Algebra.leftMulMatrix b a i i := by
    rw [LinearMap.toMatrix_apply, Basis.smulTower_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_smul, Basis.smulTower_repr_mk, map_smul,
      Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      _root_.Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [LinearMap.trace_eq_matrix_trace k (b.smulTower c), _root_.Algebra.trace_eq_matrix_trace b,
    Matrix.trace, Matrix.trace, ← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [Matrix.diag_apply, hentry]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

end ScalarTrace

section ProductFields

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι]
  {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : (∀ i, F i) →ₐ[k] Module.End k V) (i : ι)

/-- The summand cut out by the central idempotent of the `i`th field. -/
def productFieldSummand : Submodule k V :=
  LinearMap.range (ρ (Pi.single i (1 : F i)))

private theorem productFieldSummand_mem (a : F i) (x : V) :
    ρ (Pi.single i a) x ∈ productFieldSummand ρ i := by
  refine ⟨ρ (Pi.single i a) x, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, ← Pi.single_mul, one_mul]

private theorem productFieldSummand_project (x : productFieldSummand ρ i) :
    ρ (Pi.single i (1 : F i)) (x : V) = (x : V) := by
  obtain ⟨y, hy⟩ := x.property
  change ρ (Pi.single i (1 : F i)) y = (x : V) at hy
  rw [← hy, ← Module.End.mul_apply, ← map_mul, ← Pi.single_mul, one_mul]

private def productFieldProjection (a : F i) : V →ₗ[k] productFieldSummand ρ i :=
  (ρ (Pi.single i a)).codRestrict _ (productFieldSummand_mem ρ i a)

/-- The coefficient field acts unitally on its central-idempotent summand. -/
def productFieldSummandAction : F i →ₐ[k] Module.End k (productFieldSummand ρ i) where
  toFun a := (productFieldProjection ρ i a).comp (productFieldSummand ρ i).subtype
  map_one' := by
    ext x
    exact productFieldSummand_project ρ i x
  map_zero' := by
    ext x
    change ρ (Pi.single i (0 : F i)) (x : V) = 0
    rw [Pi.single_zero, map_zero, LinearMap.zero_apply]
  map_add' a b := by
    ext x
    change ρ (Pi.single i (a + b)) (x : V) = ρ (Pi.single i a) x + ρ (Pi.single i b) x
    rw [Pi.single_add, map_add, LinearMap.add_apply]
  map_mul' a b := by
    ext x
    change ρ (Pi.single i (a * b)) (x : V) = ρ (Pi.single i a) (ρ (Pi.single i b) x)
    rw [← Module.End.mul_apply, ← map_mul, ← Pi.single_mul]
  commutes' r := by
    ext x
    have h : Pi.single i (algebraMap k (F i) r) =
        algebraMap k (∀ j, F j) r * Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst j
        simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, Pi.algebraMap_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
    change ρ (Pi.single i (algebraMap k (F i) r)) (x : V) = r • (x : V)
    rw [h, map_mul, ρ.commutes, Module.End.mul_apply, productFieldSummand_project,
      Module.algebraMap_end_apply]

/-- The vector-space structure over the coefficient field on the corresponding summand. -/
@[instance_reducible]
def productFieldSummandModule : Module (F i) (productFieldSummand ρ i) :=
  Module.compHom _ (productFieldSummandAction ρ i).toRingHom

theorem productFieldSummand_isScalarTower :
    letI := productFieldSummandModule ρ i
    IsScalarTower k (F i) (productFieldSummand ρ i) := by
  let := productFieldSummandModule ρ i
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  exact congrArg (fun f : Module.End k (productFieldSummand ρ i) => f x)
    ((productFieldSummandAction ρ i).commutes r)

/-- The `Module.finrank` of the central-idempotent summand over its own
coefficient field. This is zero by convention in infinite dimension. -/
def productFieldSummandDim : ℕ :=
  let := productFieldSummandModule ρ i
  Module.finrank (F i) (productFieldSummand ρ i)

theorem trace_productFieldSingle [FiniteDimensional k V] [FiniteDimensional k (F i)] (a : F i) :
    LinearMap.trace k V (ρ (Pi.single i a)) =
      (productFieldSummandDim ρ i : k) * _root_.Algebra.trace k (F i) a := by
  let W := productFieldSummand ρ i
  let := productFieldSummandModule ρ i
  let := productFieldSummand_isScalarTower ρ i
  let : FiniteDimensional (F i) W := Module.Finite.of_restrictScalars_finite k (F i) W
  let f := productFieldProjection ρ i a
  let g := W.subtype
  have hg : (ρ (Pi.single i a)) = g ∘ₗ f := rfl
  have hf : f ∘ₗ g = (a • (LinearMap.id : Module.End (F i) W)).restrictScalars k := by
    ext x
    rfl
  rw [hg, LinearMap.trace_comp_comm' f g, hf]
  exact trace_scalar_restrictScalars a

end ProductFields

end Langlands.Algebra
