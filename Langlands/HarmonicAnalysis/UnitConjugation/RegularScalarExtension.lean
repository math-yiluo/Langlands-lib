import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Langlands.LinearAlgebra.NonnilpotentLocus
import Langlands.RingTheory.TensorProduct.BaseChangeMaps
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Regularity is preserved and reflected by extending the scalar field -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Module Algebra.TensorProduct
open scoped TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type u) [Field F] (E : Type w) [Field E] [Algebra F E]
  (A : Type v) [Ring A] [Algebra F A]

private def adjointFamily : A →ₗ[F] Module.End F A :=
  (LieAlgebra.ad F A).toLinearMap

@[simp]
private theorem adjointFamily_apply (x : A) : adjointFamily F A x = adjointEndomorphism F x :=
  (adjointEndomorphism_eq_ad F x).symm

private theorem lieAlgebraRank_eq_polyCharpoly [FiniteDimensional F A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F A) :
    lieAlgebraRank F A = (LinearMap.polyCharpoly (adjointFamily F A) b).natTrailingDegree :=
  LieAlgebra.rank_eq_natTrailingDegree F A b

private theorem adjointFamily_baseChange [FiniteDimensional F A] :
    Langlands.LinearAlgebra.endomorphismFamilyBaseChange (adjointFamily F A) E =
      adjointFamily E (E ⊗[F] A) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  apply TensorProduct.AlgebraTensorModule.ext
  intro b y
  simp only [Langlands.LinearAlgebra.endomorphismFamilyBaseChange, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, LinearMap.tensorProduct_tmul, LinearMap.smul_apply,
    adjointFamily_apply, adjointEndomorphism_apply, tmul_mul_tmul]
  rw [TensorProduct.tmul_sub, smul_sub]
  simp [TensorProduct.smul_tmul', smul_eq_mul, mul_comm a b]

/-- Extending the field preserves the Lie rank, and preserves and reflects
regularity for the included elements, with independent scalar and algebra universes. -/
def RegularScalarExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type w) [Field E] [Algebra F E]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A],
      lieAlgebraRank E (E ⊗[F] A) = lieAlgebraRank F A ∧
      ∀ x : A, ((includeRight : A →ₐ[F] E ⊗[F] A) x) ∈ regularSet E (E ⊗[F] A) ↔
        x ∈ regularSet F A

theorem regularScalarExtension : RegularScalarExtensionStatement.{u, v, w} := by
  intro F _ E _ _ A _ _ _
  classical
  let b := Module.finBasis F A
  have hR := lieAlgebraRank_eq_polyCharpoly F A b
  have hE := lieAlgebraRank_eq_polyCharpoly E (E ⊗[F] A) (basis (R := F) E b)
  have hRank : lieAlgebraRank E (E ⊗[F] A) = lieAlgebraRank F A := by
    rw [hE, hR, ← adjointFamily_baseChange F E A,
      Langlands.LinearAlgebra.endomorphismFamilyBaseChange, LinearMap.polyCharpoly_baseChange]
    unfold Polynomial.natTrailingDegree Polynomial.trailingDegree
    rw [Polynomial.support_map_of_injective _ (MvPolynomial.map_injective _
      (FaithfulSMul.algebraMap_injective F E))]
  refine ⟨hRank, fun x => ?_⟩
  have hx := congrArg (fun f : E ⊗[F] A →ₗ[E] Module.End E (E ⊗[F] A) =>
    f ((1 : E) ⊗ₜ[F] x)) (adjointFamily_baseChange F E A)
  have hAdj : adjointEndomorphism E ((includeRight : A →ₐ[F] E ⊗[F] A) x) =
      (adjointEndomorphism F x).baseChange E := by
    simpa only [Langlands.LinearAlgebra.endomorphismFamilyBaseChange, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearMap.tensorProduct_tmul, one_smul, adjointFamily_apply,
      includeRight_apply] using hx.symm
  change adjointEta E ((includeRight : A →ₐ[F] E ⊗[F] A) x) ≠ 0 ↔ adjointEta F x ≠ 0
  rw [adjointEta, hAdj, LinearMap.charpoly_baseChange, Polynomial.coeff_map, hRank]
  simpa only [map_zero, adjointEta] using
    (FaithfulSMul.algebraMap_injective F E).ne_iff (x := adjointEta F x) (y := (0 : F))

end Langlands.HarmonicAnalysis.UnitConjugation
