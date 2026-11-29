import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizerDescent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-! # A discriminant bound for the inverse off-diagonal commutator -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Matrix Module Polynomial

universe u v

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Off" => offDiagonal F e

private theorem continuous_adjoint_coeff (k : ℕ) :
    Continuous (fun y : Levi => (adjointEndomorphism F y).charpoly.coeff k) := by
  let b := Module.finBasis F Levi
  let ι := Fin (Module.finrank F Levi)
  let f (y : Levi) := LinearMap.toMatrix b b (adjointEndomorphism F y)
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    have hlin : (fun y : Levi => f y i j) =
        fun y => b.coord i (y * b j - b j * y) := by
      funext y
      simp only [f, LinearMap.toMatrix_apply, adjointEndomorphism_apply, Basis.coord_apply]
    rw [hlin]
    exact hc.comp ((continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id))
  have hcoeff : (fun y : Levi => (adjointEndomorphism F y).charpoly.coeff k) =
      fun y => MvPolynomial.eval (fun ij : ι × ι => f y ij.1 ij.2)
        (MvPolynomial.map (Int.castRingHom F) ((Matrix.charpoly.univ ℤ ι).coeff k)) := by
    funext y
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom,
      Matrix.charpoly.univ_coeff_eval₂Hom]
    exact congrArg (fun p : F[X] => p.coeff k) (LinearMap.charpoly_toMatrix _ b).symm
  rw [hcoeff]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => hf.matrix_elem ij.1 ij.2)

omit [CompleteSpace F] in
private theorem norm_offDiagonal_determinant_factor (he : IsIdempotentElem e)
    (y : Levi) (hy : (y : A) ∈ regularSet F A) :
    ‖adjointEta F (y : A)‖ =
      ‖(adjointEndomorphism F y).charpoly.coeff (lieAlgebraRank F A)‖ *
        ‖(offDiagonalAdjoint F e y).det‖ := by
  let L := offDiagonalAdjoint F e y
  have hDet : L.det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr (offDiagonalAdjoint_bijective_of_mem_regularSet he y hy).injective)
  have hConst : L.charpoly.coeff 0 = (-1 : F) ^ Module.finrank F Off * L.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub,
      ← neg_one_smul F L, LinearMap.det_smul]
  have hC : L.charpoly.coeff 0 ≠ 0 := by
    rw [hConst]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hDet
  have hOff : L.charpoly.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hC)
  have hRank := (mem_regularSet_iff F (y : A)).mp hy
  have hLevi : (adjointEndomorphism F y).charpoly.natTrailingDegree = lieAlgebraRank F A := by
    rw [natTrailingDegree_charpoly_adjointEndomorphism he y, hOff, add_zero] at hRank
    exact hRank
  have hFactor : adjointEta F (y : A) =
      (adjointEndomorphism F y).charpoly.coeff (lieAlgebraRank F A) * L.charpoly.coeff 0 := by
    calc
      _ = (adjointEndomorphism F (y : A)).charpoly.trailingCoeff := by
        simp only [adjointEta, Polynomial.trailingCoeff, hRank]
      _ = _ := by
        rw [charpoly_adjointEndomorphism_eq_mul he y, Polynomial.trailingCoeff_mul,
          Polynomial.trailingCoeff_eq_coeff_zero hC, Polynomial.trailingCoeff, hLevi]
  rw [hFactor, norm_mul, hConst, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- On a compact Levi parameter set, the inverse off-diagonal commutator at
regular parameters is bounded by a constant times the reciprocal discriminant. -/
def RegularOffDiagonalBoundProperty (F : Type u) [NontriviallyNormedField F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (e : A) : Prop :=
  IsIdempotentElem e → ∀ K : Set (Subalgebra.centralizer F ({e} : Set A)), IsCompact K →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A → ∀ z : offDiagonal F e,
      ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C * ‖offDiagonalAdjoint F e y z‖

/-- Let `A` be a finite-dimensional normed algebra over a complete nontrivially normed
field. On a compact Levi parameter set, the inverse off-diagonal commutator at parameters
regular in `A` is bounded by a constant times the reciprocal discriminant. -/
def RegularOffDiagonalBoundStatement (F : Type u) [NontriviallyNormedField F] [CompleteSpace F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (e : A) : Prop :=
  IsIdempotentElem e → ∀ K : Set (Subalgebra.centralizer F ({e} : Set A)), IsCompact K →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A → ∀ z : offDiagonal F e,
      ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C * ‖offDiagonalAdjoint F e y z‖

theorem regularOffDiagonalBound : RegularOffDiagonalBoundStatement F A e := by
  intro he K hK
  let b := Module.finBasis F Off
  let I := Fin (Module.finrank F Off)
  let M := Matrix I I F
  let t : Module.End F Off ≃ₐ[F] M := LinearMap.toMatrixAlgEquiv b
  let f : Levi →ₗ[F] M := t.toLinearEquiv.toLinearMap.comp (offDiagonalAdjoint F e)
  let g : M →ₗ[F] (Off →L[F] Off) := LinearMap.toContinuousLinearMap.toLinearMap.comp
    t.symm.toLinearEquiv.toLinearMap
  let : IsModuleTopology F M := inferInstanceAs (IsModuleTopology F (I → I → F))
  let : SeminormedAddCommGroup (Off →L[F] Off) := ContinuousLinearMap.toSeminormedAddCommGroup
  have : IsModuleTopology F Levi := isModuleTopologyOfFiniteDimensional
  have hf : Continuous f := IsModuleTopology.continuous_of_linearMap f
  have hg : Continuous g := IsModuleTopology.continuous_of_linearMap g
  have hAdj : Continuous (fun y : Levi => g (f y).adjugate) := hg.comp hf.matrix_adjugate
  have hn : Continuous (norm : (Off →L[F] Off) → ℝ) := continuous_norm
  have hG : Continuous (fun y : Levi => ‖g (f y).adjugate‖) := hn.comp hAdj
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn (f := fun y : Levi =>
      (adjointEndomorphism F y).charpoly.coeff (lieAlgebraRank F A))
    (continuous_adjoint_coeff (e := e) (lieAlgebraRank F A)).continuousOn
  let C := max 1 R * max 1 S
  refine ⟨C, one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _),
    fun y hy hyReg z => ?_⟩
  have hIdentity := congrArg t.symm (Matrix.adjugate_mul (f y))
  change t.symm ((f y).adjugate * f y) = t.symm ((f y).det • (1 : M)) at hIdentity
  have hF : t.symm (f y) = offDiagonalAdjoint F e y := t.symm_apply_apply _
  rw [map_mul, hF, map_smul, map_one] at hIdentity
  have hz := LinearMap.congr_fun hIdentity z
  change g (f y).adjugate (offDiagonalAdjoint F e y z) = (f y).det • z at hz
  have hNormDet : (f y).det = (offDiagonalAdjoint F e y).det :=
    LinearMap.det_toMatrix b _
  have hBound : ‖(offDiagonalAdjoint F e y).det‖ * ‖z‖ ≤
      max 1 R * ‖offDiagonalAdjoint F e y z‖ := by
    rw [← hNormDet, ← norm_smul, ← hz]
    have hAdj : ‖g (f y).adjugate‖ ≤ R := by simpa only [norm_norm] using hR y hy
    exact ((g (f y).adjugate).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hAdj.trans (le_max_right _ _)) (norm_nonneg _))
  rw [norm_offDiagonal_determinant_factor he y hyReg, mul_assoc]
  calc
    _ ≤ max 1 S * (max 1 R * ‖offDiagonalAdjoint F e y z‖) :=
      mul_le_mul ((hS y hy).trans (le_max_right _ _)) hBound
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (zero_le_one.trans (le_max_left _ _))
    _ = C * ‖offDiagonalAdjoint F e y z‖ := by
      change _ = (max 1 R * max 1 S) * ‖offDiagonalAdjoint F e y z‖
      rw [← mul_assoc, mul_comm (max 1 S)]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
