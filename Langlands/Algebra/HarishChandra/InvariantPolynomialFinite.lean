import Langlands.Algebra.HarishChandra.InvariantPolynomialFiniteStatement
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Invariant.Basic

/-! # Finiteness of the symmetric algebra over the Weyl invariants -/

noncomputable section

universe u v

namespace Langlands.Algebra.HarishChandra

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Evaluations on the dual distinguish symmetric algebra elements over an
infinite field. -/
theorem symmetricAlgebra_eval_ext [Infinite k] {p q : SymmetricAlgebra k V}
    (h : ∀ ξ : Dual k V, SymmetricAlgebra.lift ξ p = SymmetricAlgebra.lift ξ q) : p = q := by
  let b := Module.Free.chooseBasis k V
  let e := SymmetricAlgebra.equivMvPolynomial b
  apply e.injective
  apply MvPolynomial.funext
  intro t
  have he : (MvPolynomial.aeval t).comp e.toAlgHom =
      SymmetricAlgebra.lift (b.constr k t) := by
    apply SymmetricAlgebra.algHom_ext
    apply b.ext
    intro i
    simp [e]
  exact DFunLike.congr_fun he p |>.trans
    ((h (b.constr k t)).trans (DFunLike.congr_fun he q).symm)

/-- Pull back a polynomial along a linear map of the dual space. -/
def symmetricAlgebraDualPullback [IsReflexive k V] (f : Dual k V →ₗ[k] Dual k V) :
    SymmetricAlgebra k V →ₐ[k] SymmetricAlgebra k V :=
  SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι k V).comp
      ((evalEquiv k V).symm.toLinearMap.comp (f.dualMap.comp (Dual.eval k V))))

@[simp]
theorem symmetricAlgebra_evaluate_pullback [IsReflexive k V]
    (f : Dual k V →ₗ[k] Dual k V) (ξ : Dual k V) (q : SymmetricAlgebra k V) :
    SymmetricAlgebra.lift ξ (symmetricAlgebraDualPullback f q) =
      SymmetricAlgebra.lift (f ξ) q := by
  have he : (SymmetricAlgebra.lift ξ).comp (symmetricAlgebraDualPullback f) =
      SymmetricAlgebra.lift (f ξ) := by
    apply SymmetricAlgebra.algHom_ext
    ext v
    change SymmetricAlgebra.lift ξ (symmetricAlgebraDualPullback f (SymmetricAlgebra.ι k V v)) =
      SymmetricAlgebra.lift (f ξ) (SymmetricAlgebra.ι k V v)
    simp only [symmetricAlgebraDualPullback, LinearMap.comp_apply, SymmetricAlgebra.lift_ι_apply,
      LinearEquiv.coe_coe,
      apply_evalEquiv_symm_apply, LinearMap.dualMap_apply, Dual.eval_apply]
  exact DFunLike.congr_fun he q

variable {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [Infinite k] (H : LieSubalgebra k L)

private abbrev reflectionAction : MulSemiringAction (rootReflectionGroup H) (SymmetricAlgebra k H) where
  smul s q := symmetricAlgebraDualPullback s.1.symm.toLinearMap q
  one_smul q := symmetricAlgebra_eval_ext fun ξ => by
    change SymmetricAlgebra.lift ξ
        (symmetricAlgebraDualPullback (1 : rootReflectionGroup H).1.symm.toLinearMap q) =
      SymmetricAlgebra.lift ξ q
    rw [symmetricAlgebra_evaluate_pullback]
    rfl
  mul_smul s t q := symmetricAlgebra_eval_ext fun ξ => by
    change SymmetricAlgebra.lift ξ (symmetricAlgebraDualPullback (s * t).1.symm.toLinearMap q) =
      SymmetricAlgebra.lift ξ (symmetricAlgebraDualPullback s.1.symm.toLinearMap
        (symmetricAlgebraDualPullback t.1.symm.toLinearMap q))
    simp only [symmetricAlgebra_evaluate_pullback, LinearEquiv.coe_coe]
    rfl
  smul_zero s := map_zero (symmetricAlgebraDualPullback s.1.symm.toLinearMap)
  smul_add s := map_add (symmetricAlgebraDualPullback s.1.symm.toLinearMap)
  smul_one s := map_one (symmetricAlgebraDualPullback s.1.symm.toLinearMap)
  smul_mul s := map_mul (symmetricAlgebraDualPullback s.1.symm.toLinearMap)

/-- A finite root-reflection group makes the symmetric algebra a finite
module over the subalgebra of polynomials with invariant evaluation. -/
theorem symmetricAlgebra_finite_reflectionInvariantSubalgebra
    [Finite (rootReflectionGroup H)] :
    Module.Finite (reflectionInvariantSubalgebra H) (SymmetricAlgebra k H) := by
  let : MulSemiringAction (rootReflectionGroup H) (SymmetricAlgebra k H) := reflectionAction H
  let : Algebra.IsInvariant (reflectionInvariantSubalgebra H) (SymmetricAlgebra k H)
      (rootReflectionGroup H) :=
    ⟨fun q hq => ⟨⟨q, fun s ξ => by
      have hs := congrArg (SymmetricAlgebra.lift ξ) (hq s⁻¹)
      change SymmetricAlgebra.lift ξ
          (symmetricAlgebraDualPullback s.1.symm.symm.toLinearMap q) =
        SymmetricAlgebra.lift ξ q at hs
      simpa only [symmetricAlgebra_evaluate_pullback, LinearEquiv.symm_symm,
        LinearEquiv.coe_coe] using hs⟩, rfl⟩⟩
  let e := SymmetricAlgebra.equivMvPolynomial (Module.finBasis k H)
  let : Algebra.FiniteType k (SymmetricAlgebra k H) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  let : Algebra.FiniteType (reflectionInvariantSubalgebra H) (SymmetricAlgebra k H) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  exact (Algebra.IsInvariant.isIntegral (reflectionInvariantSubalgebra H)
    (SymmetricAlgebra k H) (rootReflectionGroup H)).finite

/-- The finite-module statement, with both universes free. -/
theorem invariantPolynomialFinite : InvariantPolynomialFiniteStatement.{u, v} := by
  intro k _ _ L _ _ _ H _
  exact symmetricAlgebra_finite_reflectionInvariantSubalgebra H

end Langlands.Algebra.HarishChandra
