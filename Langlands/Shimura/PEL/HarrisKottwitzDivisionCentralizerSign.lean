import Langlands.BushnellKutzko.PureStratumTopNonsplitProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalSemisimple
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.PEL.HarrisKottwitzStableCentralizerSign
import Langlands.Shimura.Unitary.SplitSymmetricCondition

/-! # Constancy of the Harris centralizer sign for rational division points -/

noncomputable section

open NumberField Algebra Polynomial
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open Langlands.CentralSimple

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem reducedCharpoly_eq_minpoly_pow (hD : D.IsDivision) (a : A) :
    letI := D.finite
    letI := D.central
    letI := D.simple
    ∃ k : ℕ, reducedCharpoly F A a = minpoly F a ^ k := by
  let := D.finite
  let := D.central
  let := D.simple
  let := D.divisionRingOfIsDivision hD
  classical
  let b := Module.finBasis F A
  let p := minpoly F a
  have hp : Irreducible p := minpoly.irreducible (IsIntegral.of_finite F a)
  have hzero : aeval (Algebra.leftMulMatrix b a) p = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdiv := BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero _ _ hzero
  rw [charpoly_leftMulMatrix_eq_reducedCharpoly_pow F A] at hdiv
  have hn : reducedDegree F A = n := by
    change Nat.sqrt (Module.finrank F A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have hdegree : reducedDegree F A ≠ 0 := by
    rw [hn]
    exact Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one D.rank_gt_one)
  obtain ⟨k, _, hk⟩ :=
    (dvd_prime_pow hp.prime _).mp ((dvd_pow_self _ hdegree).trans hdiv)
  exact ⟨k, eq_of_monic_of_associated (reducedCharpoly_monic F A a)
    ((minpoly.monic (IsIntegral.of_finite F a)).pow k) hk⟩

/-- Every eigenvalue of a rational point has the same multiplicity at a given
real place. The reduced polynomial is a power of its separable minimal polynomial. -/
theorem rootMultiplicity_diagonalPoints_of_isDivision (hD : D.IsDivision)
    (γ : D.rationalInvolution.similitudes) (τ : E →+* ℝ) :
    ∃ k : ℕ, ∀ z ∈ (pointMatrices D C (D.rationalInvolution.diagonalPoints ℝ γ) τ).charpoly.roots,
      (pointMatrices D C (D.rationalInvolution.diagonalPoints ℝ γ) τ).charpoly.rootMultiplicity z =
        k := by
  let := D.finite
  let := D.central
  let := D.simple
  let := D.divisionRingOfIsDivision hD
  let : Algebra E ℝ := τ.toAlgebra
  let : Algebra F ℂ := (Φ τ).toAlgebra
  let a : A := D.rationalInvolution.underlyingUnit γ
  obtain ⟨k, hk⟩ := reducedCharpoly_eq_minpoly_pow D hD a
  have hmatrix :
      (reducedCharpoly F A a).map (Φ τ) =
        (pointMatrices D C (D.rationalInvolution.diagonalPoints ℝ γ) τ).charpoly := by
    rw [pointMatrices, show (D.rationalInvolution.diagonalPoints ℝ γ).realElement =
      (1 : ℝ) ⊗ₜ[ℚ] a from rfl, CentralSimpleUnitaryData.realMatrixEquiv,
      HarrisSignatureCharts.realMatrixEquiv_tmul]
    exact FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
      (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) a
  rw [← hmatrix, hk, Polynomial.map_pow]
  let q := (minpoly F a).map (Φ τ)
  have hsep : q.Separable :=
    (minpoly.irreducible (IsIntegral.of_finite F a)).separable.map (f := Φ τ)
  have hq : q ≠ 0 := hsep.ne_zero
  refine ⟨k, fun z hz => ?_⟩
  change (q ^ k).rootMultiplicity z = k
  have hmult (j : ℕ) : (q ^ j).rootMultiplicity z = j * q.rootMultiplicity z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]
  have hpos : 0 < (q ^ k).rootMultiplicity z :=
    (rootMultiplicity_pos (pow_ne_zero _ hq)).mpr ((mem_roots (pow_ne_zero _ hq)).mp hz)
  have hsimple : q.rootMultiplicity z = 1 := by
    rw [hmult] at hpos
    have hne := (Nat.pos_of_mul_pos_left hpos).ne'
    exact Nat.le_antisymm (rootMultiplicity_le_one_of_separable hsep z) (Nat.one_le_iff_ne_zero.mpr hne)
  rw [hmult, hsimple, mul_one]

/-- The sign at a rational division point agrees with the sign at every real
representative of its stable class. -/
theorem centralizerSign_eq_of_isStablyConjugate_diagonalPoints (hD : D.IsDivision)
    (γ : D.rationalInvolution.similitudes) {x : D.rationalInvolution.Points ℝ}
    (h : IsStablyConjugate D (D.rationalInvolution.diagonalPoints ℝ γ) x) :
    centralizerSign D C (D.rationalInvolution.diagonalPoints ℝ γ) = centralizerSign D C x :=
  centralizerSign_eq_of_isStablyConjugate_of_rootMultiplicity D C
    (isSemisimple_diagonalPoints_of_division D C hD γ) h
    (rootMultiplicity_diagonalPoints_of_isDivision D C hD γ)

end Langlands.Shimura.KottwitzReal
