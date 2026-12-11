import Langlands.Algebra.LieHomExponentialConjugationProof
import Langlands.Representation.Archimedean.ComplexPermutationKMap
import Langlands.Representation.Archimedean.ComplexSphericalLieGroup
import Langlands.Representation.Archimedean.Kostant.ProductOppositeDualWeightProof
import Langlands.Representation.RealReductive.ComplexCoefficientDualCompactWeightStatement

noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

private theorem exp_mul_exp_neg {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (Y : A) : exp Y * exp (-Y) = 1 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.refl Y).neg_right, add_neg_cancel, exp_zero]

/-- Conjugate the lower Borel in the first factor by the reversing permutation. -/
theorem complexCoefficientDualCompactWeight : ComplexCoefficientDualCompactWeightStatement.{w} := by
  classical
  intro n W _ _ _ ξ wt hirr hwt c hc
  let c₀ (b : Bool) (i : Fin n) : ℝ := if b then c i else -c i.rev
  have hc₀ : ∀ b, StrictAnti (c₀ b) := by
    intro b i j hij
    cases b
    · exact neg_lt_neg (hc (Fin.rev_lt_rev.mpr hij))
    · exact hc hij
  obtain ⟨v, hv⟩ := hwt
  have hv' : IsProductHighestWeightVector ξ (fun b i => (wt b i : ℂ)) v := hv
  obtain ⟨f, -, hf⟩ := productOppositeDualWeight Bool (fun _ => n) W ξ hirr c₀
    (fun b => (hc₀ b).injective) (fun b i => (wt b i : ℂ)) v (hv'.for_grading hc₀)
  let M := Matrix (Fin n) (Fin n) ℂ
  let B := Bool → M
  let P := ComplexPermutation.permUnitary (Fin.revPerm (n := n))
  obtain ⟨Y, -, hY⟩ := ComplexSphericalLieGroup.exists_skew_exp_eq (P : M) P.2
  have hπ : (Fin.revPerm (n := n))⁻¹ = Fin.revPerm := Fin.revPerm_symm
  have hPP : (P : M) * (P : M) = 1 := by
    change (Fin.revPerm (n := n)).permMatrix ℂ * Fin.revPerm.permMatrix ℂ = 1
    conv_lhs => congr; skip; rw [← hπ]
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hYneg : exp (-Y) = (P : M) := by
    calc
      exp (-Y) = (P : M) * ((P : M) * exp (-Y)) := by rw [← mul_assoc, hPP, one_mul]
      _ = (P : M) := by rw [← hY, exp_mul_exp_neg, mul_one]
  let A : B := fun b => if b then 0 else Y
  let C (X : B) : B := fun b =>
    if b then X b else Matrix.of fun i j => X b i.rev j.rev
  have hC (X : B) : exp A * X * exp (-A) = C X := by
    let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
    let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M
    funext b
    let eval := Pi.evalRingHom (fun _ : Bool => M) b
    have heval : Continuous eval := continuous_apply b
    change eval (exp A * X * exp (-A)) = C X b
    rw [map_mul, map_mul, map_exp eval heval, map_exp eval heval, map_neg]
    change exp (A b) * X b * exp (-A b) = C X b
    cases b
    · change exp Y * X false * exp (-Y) = _
      rw [hY, hYneg]
      change (Fin.revPerm (n := n)).permMatrix ℂ * X false * Fin.revPerm.permMatrix ℂ = _
      unfold Equiv.Perm.permMatrix
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext i j
      simp [C, Matrix.submatrix_apply, Fin.revPerm_symm]
    · change exp (0 : M) * X true * exp (-(0 : M)) = X true
      simp
  let δ := contragredientLie ξ
  let b := Module.finBasis ℂ (Module.Dual ℂ W)
  let N := Matrix (Fin (Module.finrank ℂ (Module.Dual ℂ W)))
    (Fin (Module.finrank ℂ (Module.Dual ℂ W))) ℂ
  let e : Module.End ℂ (Module.Dual ℂ W) ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv b
  let eB : B ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool :=
    { LinearEquiv.refl ℂ B with map_lie' := fun {_ _} => rfl }
  let F : B →ₗ⁅ℂ⁆ N := e.toAlgHom.toLieHom.comp (δ.comp eB.toLieHom)
  have hF : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  let T := e.symm (exp (F A))
  let S := e.symm (exp (-F A))
  have hST : S * T = 1 := by
    let : NormedAlgebra ℚ N := NormedAlgebra.restrictScalars ℚ ℂ N
    apply e.injective
    simp only [map_mul, map_one, S, T, AlgEquiv.apply_symm_apply]
    rw [← exp_add_of_commute (Commute.refl (F A)).neg_left, neg_add_cancel, exp_zero]
  have hcov (X : B) : δ (HarrisUnitaryLieAlgebra.mk X) * T =
      T * δ (HarrisUnitaryLieAlgebra.mk (C X)) := by
    have hCX : C (C X) = X := by
      funext a
      cases a
      · ext i j
        simp [C, Fin.rev_rev]
      · rfl
    have h := lieHomExponentialConjugation B N F hF (C X) A
    rw [hC, hCX] at h
    have h' : δ (HarrisUnitaryLieAlgebra.mk X) =
        T * δ (HarrisUnitaryLieAlgebra.mk (C X)) * S := by
      apply e.injective
      simp only [map_mul, T, S, AlgEquiv.apply_symm_apply]
      exact h
    conv_lhs => rw [h']
    rw [mul_assoc (T * δ (HarrisUnitaryLieAlgebra.mk (C X))), hST, mul_one]
  have hTf : T f ≠ 0 := by
    intro hz
    apply hf.1
    calc
      f = (S * T) f := by rw [hST, Module.End.one_apply]
      _ = 0 := by rw [Module.End.mul_apply, hz, map_zero]
  refine ⟨T f, hTf, ?_, ?_⟩
  · intro X hX
    change δ (HarrisUnitaryLieAlgebra.mk X) (T f) = 0
    rw [← Module.End.mul_apply, hcov, Module.End.mul_apply]
    have hh := hf.2.1 (C X) (by
      intro a i j hij
      cases a
      · exact hX false i.rev j.rev (by simpa [c₀] using hij)
      · exact hX true i j hij)
    rw [show δ (HarrisUnitaryLieAlgebra.mk (C X)) f = 0 from hh, map_zero]
  · intro X hX
    change δ (HarrisUnitaryLieAlgebra.mk X) (T f) =
      (∑ a : Bool, ∑ i : Fin n,
        (if a then -(wt true i : ℂ) else -(wt false i.rev : ℂ)) * X a i i) • T f
    rw [← Module.End.mul_apply, hcov, Module.End.mul_apply]
    have hh := hf.2.2 (C X) (by
      intro a i j hij
      cases a
      · exact hX false i.rev j.rev (fun h => hij (Fin.rev_injective h))
      · exact hX true i j hij)
    rw [show δ (HarrisUnitaryLieAlgebra.mk (C X)) f = _ from hh, map_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    cases a
    · simpa [C, Fin.rev_rev] using
        Equiv.sum_comp Fin.revPerm (fun i => -(wt false i.rev : ℂ) * X false i i)
    · rfl

end Langlands.RealReductive
