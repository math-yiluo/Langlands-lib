import Langlands.HarmonicAnalysis.UnitConjugation.EndomorphismAdjointMultiplicity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # The minimum commutator zero multiplicity in a split matrix algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Matrix Module Polynomial
open scoped DirectSum

universe u v

/-- The adjoint characteristic polynomial is preserved by an algebra equivalence. -/
theorem charpoly_adjointEndomorphism_algEquiv
    {F : Type u} [Field F] {A : Type v} {B : Type*} [Ring A] [Ring B] [Algebra F A]
    [Algebra F B] [FiniteDimensional F A] [FiniteDimensional F B] (e : A ≃ₐ[F] B) (x : A) :
    (adjointEndomorphism F (e x)).charpoly = (adjointEndomorphism F x).charpoly := by
  rw [← e.toLinearEquiv.charpoly_conj (adjointEndomorphism F x)]
  congr 1
  ext1 y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change adjointEndomorphism F (e x) (e z) =
    e (adjointEndomorphism F x (e.symm (e z)))
  simp only [adjointEndomorphism_apply, AlgEquiv.symm_apply_apply, map_sub, map_mul]

/-- The zero multiplicity in a full matrix algebra is at least the matrix size.
At equality the matrix is diagonal in a basis with distinct eigenvalues. -/
def MatrixAdjointMultiplicityStatement : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι F),
    Fintype.card ι ≤ (adjointEndomorphism F X).charpoly.natTrailingDegree ∧
    ((adjointEndomorphism F X).charpoly.natTrailingDegree ≤ Fintype.card ι →
      ∃ (a : ι → F) (e : Matrix ι ι F ≃ₐ[F] Matrix ι ι F), Injective a ∧ e X = diagonal a)

theorem matrixAdjointMultiplicity : MatrixAdjointMultiplicityStatement.{u, v} := by
  classical
  intro F _ _ ι _ _ X
  let V := ι → F
  let j : Matrix ι ι F ≃ₐ[F] End F V := Matrix.toLinAlgEquiv'
  let T := j X
  let s := T.charpoly.roots.toFinset
  have hs (a : F) : a ∈ s ↔ T.HasEigenvalue a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero)
  let U (a : s) := T.maxGenEigenspace (a : F)
  let P := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (Langlands.isInternal_finset_maxGenEigenspace T s hs)
  let E : (∀ a : s, U a) ≃ₗ[F] V :=
    (DirectSum.linearEquivFunOnFintype F s (fun a => ↥(U a))).symm.trans P
  have hE (a : s) (v : U a) : E (Pi.single a v) = (v : V) := by
    change P ((DirectSum.linearEquivFunOnFintype F s (fun a => ↥(U a))).symm (Pi.single a v)) = _
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    exact DirectSum.coeLinearMap_lof U a v
  let d (a : s) := finrank F (U a)
  have htotal : ∑ a : s, d a = Fintype.card ι := by
    rw [← Module.finrank_pi_fintype, E.finrank_eq, Module.finrank_pi]
  have hBound : (∑ a : s, d a ^ 2) ≤ (adjointEndomorphism F X).charpoly.natTrailingDegree := by
    rw [← charpoly_adjointEndomorphism_algEquiv j]
    exact endomorphismAdjointMultiplicity F V T s hs
  have hd (a : s) : 0 < d a := by
    have he : T.eigenspace (a : F) ≠ ⊥ := (hs _).mp a.property
    have hU : U a ≠ ⊥ := ne_bot_of_le_ne_bot he Module.End.eigenspace_le_maxGenEigenspace
    exact Nat.pos_of_ne_zero (fun h => hU (Submodule.finrank_eq_zero.mp h))
  have hle (a : s) : d a ≤ d a ^ 2 := by
    have ha : 1 ≤ d a := hd a
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (d a) ha
  refine ⟨by
    rw [← htotal]
    exact (Finset.sum_le_sum fun a _ => hle a).trans hBound, fun hmin => ?_⟩
  have hOne (a : s) : d a = 1 := by
    by_contra h
    have hlt : 1 < d a := by have := hd a; omega
    have hsq : d a < d a ^ 2 := by
      simpa only [pow_two, mul_one] using Nat.mul_lt_mul_of_pos_left hlt (hd a)
    have hsum := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hle i)
      ⟨a, Finset.mem_univ a, hsq⟩
    exact (not_lt_of_ge (hBound.trans (hmin.trans_eq htotal.symm))) hsum
  have hEigen (a : s) (v : U a) : T (v : V) = (a : F) • (v : V) := by
    have he : T.eigenspace (a : F) ≠ ⊥ := (hs _).mp a.property
    have hef : 0 < finrank F (T.eigenspace (a : F)) := Nat.pos_of_ne_zero
      (fun h => he (Submodule.finrank_eq_zero.mp h))
    have hEq : T.eigenspace (a : F) = U a :=
      Submodule.eq_of_le_of_finrank_le Module.End.eigenspace_le_maxGenEigenspace
        (by change d a ≤ _; rw [hOne]; exact hef)
    exact Module.End.mem_eigenspace_iff.mp (hEq.symm ▸ v.property)
  have hcard : Fintype.card ι = Fintype.card s := by
    simpa [hOne] using htotal.symm
  let i := Fintype.equivOfCardEq hcard
  let R (a : s) : F ≃ₗ[F] U a :=
    LinearEquiv.ofFinrankEq F (U a) (by rw [Module.finrank_self]; exact (hOne a).symm)
  let e := (LinearEquiv.piCongrRight R).trans E
  let b := ((Pi.basisFun F s).map e).reindex i.symm
  have hB (k : ι) : b k = (R (i k) 1 : V) := by
    simp only [b, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply, Pi.basisFun_apply,
      e, LinearEquiv.trans_apply]
    rw [show (LinearEquiv.piCongrRight R) (Pi.single (i k) (1 : F)) =
        Pi.single (i k) (R (i k) 1) from by
      funext a
      by_cases ha : a = i k
      · subst a; simp [LinearEquiv.piCongrRight_apply]
      · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne ha], hE]
  let a : ι → F := fun k => (i k : F)
  refine ⟨a, j.trans (LinearMap.toMatrixAlgEquiv b), Subtype.coe_injective.comp i.injective, ?_⟩
  ext k l
  change (LinearMap.toMatrix b b T) k l = diagonal a k l
  rw [LinearMap.toMatrix_apply, show T (b l) = a l • b l by rw [hB, hEigen], map_smul]
  by_cases hkl : k = l
  · subst l
    simp
  · simp [hkl]

end Langlands.HarmonicAnalysis.UnitConjugation
