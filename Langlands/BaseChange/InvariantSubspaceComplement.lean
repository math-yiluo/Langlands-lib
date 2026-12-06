import Langlands.LinearAlgebra.MatrixTransposeConjugateProof
import Mathlib.LinearAlgebra.Matrix.Dual

namespace Langlands.BaseChange

universe u v

open Module

private theorem endomorphism_equivariantDual
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) :
    ∃ e : V ≃ₗ[K] Dual K V, ∀ x y, e (T x) y = e x (T y) := by
  classical
  let b := Module.finBasis K V
  let A := LinearMap.toMatrix b b T
  obtain ⟨g, hg⟩ := matrixTransposeConjugate K (finrank K V) A
  let G : Matrix (Fin (finrank K V)) (Fin (finrank K V)) K := g
  let H : Matrix (Fin (finrank K V)) (Fin (finrank K V)) K := ↑g⁻¹
  have hHG : H * G = 1 := g.inv_mul
  have hGH : G * H = 1 := g.mul_inv
  have hGA : G * A = A.transpose * G := by
    calc
      G * A = (G * A * H) * G := by rw [mul_assoc (G * A), hHG, mul_one]
      _ = A.transpose * G := by rw [show G * A * H = A.transpose from hg]
  let f := Matrix.toLin b b.dualBasis G
  let fInv := Matrix.toLin b.dualBasis b H
  have hleft : fInv.comp f = LinearMap.id := by
    change (Matrix.toLin b.dualBasis b H).comp (Matrix.toLin b b.dualBasis G) = _
    rw [← Matrix.toLin_mul b b.dualBasis b, hHG, Matrix.toLin_one]
  have hright : f.comp fInv = LinearMap.id := by
    change (Matrix.toLin b b.dualBasis G).comp (Matrix.toLin b.dualBasis b H) = _
    rw [← Matrix.toLin_mul b.dualBasis b b.dualBasis, hGH, Matrix.toLin_one]
  let e : V ≃ₗ[K] Dual K V :=
    { f with
      invFun := fInv
      left_inv := fun x => LinearMap.congr_fun hleft x
      right_inv := fun x => LinearMap.congr_fun hright x }
  have hcomp : f.comp T = (Dual.transpose (R := K) T).comp f := by
    apply (LinearMap.toMatrix b b.dualBasis).injective
    rw [LinearMap.toMatrix_comp b b b.dualBasis,
      LinearMap.toMatrix_comp b b.dualBasis b.dualBasis, LinearMap.toMatrix_transpose]
    change LinearMap.toMatrix b b.dualBasis (Matrix.toLin b b.dualBasis G) * A =
      A.transpose * LinearMap.toMatrix b b.dualBasis (Matrix.toLin b b.dualBasis G)
    rw [LinearMap.toMatrix_toLin, hGA]
  exact ⟨e, fun x y => LinearMap.congr_fun (LinearMap.congr_fun hcomp x) y⟩

/-- Invariant subspaces of complementary dimensions are in bijection. -/
def InvariantSubspaceComplementStatement : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (d : ℕ), d ≤ finrank K V →
      Nonempty
        ({W : Submodule K V // (∀ x ∈ W, T x ∈ W) ∧ finrank K W = d} ≃
         {W : Submodule K V //
           (∀ x ∈ W, T x ∈ W) ∧ finrank K W = finrank K V - d})

/-- Take the annihilator after identifying the endomorphism with its dual. -/
theorem invariantSubspaceComplement : InvariantSubspaceComplementStatement.{u, v} := by
  intro K _ V _ _ _ T d hd
  obtain ⟨e, he⟩ := endomorphism_equivariantDual T
  let forward (W : {W : Submodule K V // (∀ x ∈ W, T x ∈ W) ∧ finrank K W = d}) :
      {S : Submodule K V // (∀ x ∈ S, T x ∈ S) ∧ finrank K S = finrank K V - d} := by
    refine ⟨W.1.dualAnnihilator.comap e.toLinearMap, ?_, ?_⟩
    · intro x hx
      change e (T x) ∈ W.1.dualAnnihilator
      refine (Submodule.mem_dualAnnihilator _).mpr fun y hy => ?_
      rw [he]
      exact (Submodule.mem_dualAnnihilator _).mp hx (T y) (W.2.1 y hy)
    · rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W.1
      have hdim := W.2.2
      omega
  let inverse (S : {S : Submodule K V //
      (∀ x ∈ S, T x ∈ S) ∧ finrank K S = finrank K V - d}) :
      {W : Submodule K V // (∀ x ∈ W, T x ∈ W) ∧ finrank K W = d} := by
    refine ⟨(S.1.map e.toLinearMap).dualCoannihilator, ?_, ?_⟩
    · intro x hx
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro φ hφ
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hφ
      change e y (T x) = 0
      rw [← he]
      exact (Submodule.mem_dualCoannihilator _).mp hx (e (T y))
        (Submodule.mem_map_of_mem (S.2.1 y hy))
    · have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
        (S.1.map e.toLinearMap)
      rw [LinearEquiv.finrank_map_eq] at h
      have hdim := S.2.2
      omega
  refine ⟨⟨forward, inverse, ?_, ?_⟩⟩
  · intro W
    apply Subtype.ext
    change ((W.1.dualAnnihilator.comap e.toLinearMap).map e.toLinearMap).dualCoannihilator = W.1
    rw [Submodule.map_comap_eq_of_surjective e.surjective,
      Subspace.dualAnnihilator_dualCoannihilator_eq]
  · intro S
    apply Subtype.ext
    change ((S.1.map e.toLinearMap).dualCoannihilator.dualAnnihilator).comap e.toLinearMap = S.1
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
      Submodule.comap_map_eq_of_injective e.injective]

end Langlands.BaseChange
