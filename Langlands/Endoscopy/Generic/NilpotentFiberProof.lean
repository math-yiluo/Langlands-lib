import Langlands.Endoscopy.Generic.NilpotentFiber
import Langlands.Analysis.PolynomialRootClustering
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The characteristic polynomial detects nilpotence -/

namespace Langlands.Endoscopy.Generic

private theorem continuousCoefficients {E ι : Type} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι E => polynomialLowerCoefficients (Fintype.card ι) A.charpoly) := by
  refine continuous_pi fun i => ?_
  have h : (fun A : Matrix ι ι E => polynomialLowerCoefficients (Fintype.card ι) A.charpoly i) =
      fun A => MvPolynomial.eval (fun ij : ι × ι => A ij.1 ij.2)
        (MvPolynomial.map (Int.castRingHom E) ((Matrix.charpoly.univ ℤ ι).coeff i)) := by
    funext A
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2)

theorem nilpotentFiber : NilpotentFiberStatement := by
  intro F _ _ _ E _ _ _ _ _ _ ι _ _ G V _ act
  let n := Fintype.card ι
  let e := (Module.finBasis F (Fin n → E)).equivFun
  refine ⟨_, fun x => e (polynomialLowerCoefficients n x.val.charpoly), ?_, ?_, ?_⟩
  · exact (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp
      (continuousCoefficients.comp continuous_subtype_val)
  · intro g x
    dsimp only
    rw [act, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · ext x
    change e _ = e (polynomialLowerCoefficients n (0 : Matrix ι ι E).charpoly) ↔ _
    rw [e.injective.eq_iff]
    constructor
    · intro h
      have he := polynomial_eq_of_lowerCoefficients_eq x.val.charpoly_monic
        (Matrix.charpoly_monic 0) x.val.charpoly_natDegree_eq_dim
        (Matrix.charpoly_natDegree_eq_dim 0) h
      exact ⟨n, by simpa only [he, Matrix.charpoly_zero, map_pow, Polynomial.aeval_X] using
        x.val.aeval_self_charpoly⟩
    · intro h
      have he := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
      rw [he, Matrix.charpoly_zero]

end Langlands.Endoscopy.Generic
