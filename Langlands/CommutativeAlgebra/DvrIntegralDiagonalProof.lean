import Langlands.CommutativeAlgebra.DvrIntegralDiagonal
import Mathlib.RingTheory.Localization.BaseChange

/-! # An integral multiple of the generic separability tensor -/

open scoped TensorProduct
open Algebra.TensorProduct

namespace Langlands.CommutativeAlgebra

/-- One power of the given uniformizer clears a denominator in any localized module. -/
private theorem clearUniformizerDenominator {R K M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] {t : R} (ht : Irreducible t) (z : K ⊗[R] M) :
    ∃ (d : ℕ) (m : M), (1 : K) ⊗ₜ[R] m = (t ^ d) • z := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K M 1) z
  change (s : R) • z = (1 : K) ⊗ₜ[R] m at hs
  obtain ⟨d, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero s.property) ht
  refine ⟨d, (u : R) • m, ?_⟩
  rw [TensorProduct.tmul_smul, ← hs, ← mul_smul, mul_comm, hu]

/-- Clear a single denominator in the generic diagonal and descend its identities by flatness. -/
theorem dvrIntegralDiagonal : DvrIntegralDiagonalStatement := by
  intro R K A _ _ _ _ _ _ _ _ _ _ hU t ht
  obtain ⟨p, hp, hμ⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp hU
  let i : A →ₐ[R] K ⊗[R] A := includeRight
  -- Identify the generic tensor square with the base change of the integral one.
  let E := ((cancelBaseChange R K K (K ⊗[R] A) A).trans
    (Algebra.TensorProduct.assoc R R K K A A)).symm.restrictScalars R
  let f : A ⊗[R] A →ₐ[R] (K ⊗[R] A) ⊗[K] (K ⊗[R] A) := E.toAlgHom.comp includeRight
  have hf (x y : A) : f (x ⊗ₜ[R] y) = i x ⊗ₜ[K] i y := rfl
  have finj : Function.Injective f :=
    E.injective.comp (includeRight_injective (B := A ⊗[R] A) (IsFractionRing.injective R K))
  have compat (w : A ⊗[R] A) : i (lmul' R w) = lmul' K (f w) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y => rw [hf, lmul'_apply_tmul, lmul'_apply_tmul, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨d, e, he⟩ := clearUniformizerDenominator ht (E.symm p)
  have fe : f e = (t ^ d) • p := by
    change E ((1 : K) ⊗ₜ[R] e) = _
    rw [he, map_smul, E.apply_symm_apply]
  refine ⟨d, e, ?_, ?_⟩
  · intro x
    apply finj
    rw [map_mul, map_sub, hf, hf, map_one, fe, mul_smul_comm, hp, smul_zero, map_zero]
  · have iinj : Function.Injective i := includeRight_injective (IsFractionRing.injective R K)
    apply iinj
    rw [compat, fe, AlgHom.map_smul_of_tower, hμ, i.commutes, Algebra.smul_def, mul_one]

end Langlands.CommutativeAlgebra
