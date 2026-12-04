import Langlands.GroupScheme.Torus.BaseChange
import Langlands.Shimura.Coefficients.CoefficientLinearDescent
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientChartTransport
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-! # The regular highest weight on the distinguished Harris Lie factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField AlgebraInvolution _root_.Algebra Langlands.Archimedean AlgebraicCurve
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Places" => (E →+* ℝ)
local notation "place" => C.distinguished
local notation "Mat" S:max => Matrix (Fin n) (Fin n) S
local notation "Alg" S:max => (S ⊗[K] (K ⊗[ℚ] A))
local notation "Gcoeff" => AlgebraInvolution.baseChange D.rationalInvolution K

section MatrixDifferential

variable (S : Type) [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S] [IsScalarTower K ℂ S]

/-- The linear action of the distinguished matrix tangent in the algebraic coefficient. -/
def cmHarrisMatrixDifferential : Mat S →ₗ[S] Module.End S (S ⊗[K] W) where
  toFun M := ρ.tangentDifferential (cmHarrisCoefficientTangent (K := K) D C S M) 0 (cmHarrisCoefficientTangent_eqn D C S M)
  map_add' M N := ρ.tangentDifferential_add (cmHarrisCoefficientTangent_eqn D C S M) (cmHarrisCoefficientTangent_eqn D C S N)
    (cmHarrisCoefficientTangent_eqn D C S (M + N)) (map_add (cmHarrisCoefficientTangent D C S) M N) (zero_add 0).symm
  map_smul' c M := ρ.tangentDifferential_smul c (cmHarrisCoefficientTangent_eqn D C S M)
    (cmHarrisCoefficientTangent_eqn D C S (c • M)) (map_smul (cmHarrisCoefficientTangent D C S) c M) (mul_zero c).symm

private theorem const_smul {S₀ : Type} [Field S₀] [Algebra K S₀] [Algebra S₀ S]
    [IsScalarTower K S₀ S] (c : S₀) (w : S₀ ⊗[K] W) :
    (constantVector (c • w) : S ⊗[K] W) = (algebraMap S₀ S c) • constantVector w := by
  induction w using TensorProduct.inductionOn with
  | tmul s w =>
    simp only [constantVector, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, _root_.map_mul]
    rfl
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]

/-- The distinguished matrix differential commutes with complex scalar extension. -/
theorem cmHarrisMatrixDifferential_constantVector (M : Mat ℂ) (v : ℂ ⊗[K] W) :
    cmHarrisMatrixDifferential D C ρ S (M.map (algebraMap ℂ S)) (constantVector v) =
      constantVector (cmHarrisMatrixDifferential D C ρ ℂ M v) := by
  let f := IsScalarTower.toAlgHom K ℂ S
  let X := cmHarrisCoefficientTangent (K := K) D C ℂ M
  have hX' : changeCoefficients f X + (Gcoeff).baseChange S (changeCoefficients f X) = algebraMap S (Alg S) (f 0) := by
    rw [cmHarrisCoefficientTangent_change D C M, map_zero]
    exact cmHarrisCoefficientTangent_eqn D C S _
  have he := ρ.tangentDifferential_map f X 0 (cmHarrisCoefficientTangent_eqn D C ℂ M) hX' v
  have hh := ρ.tangentDifferential_congr hX' (cmHarrisCoefficientTangent_eqn D C S (M.map (algebraMap ℂ S)))
    (cmHarrisCoefficientTangent_change D C M) (map_zero f)
  exact (LinearMap.congr_fun hh _).symm.trans he

end MatrixDifferential

section Descent

variable {S : Type} [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S] [IsScalarTower K ℂ S]

private inductive WeightEquation (n : ℕ) where
  | upper (i j : Fin n) (h : i < j)
  | diagonal (i : Fin n)

private def WeightEquation.matrix {n : ℕ} {S : Type} [Field S] :
    WeightEquation n → Matrix (Fin n) (Fin n) S
  | .upper i j _ => Matrix.single i j 1
  | .diagonal i => Matrix.single i i 1

private def WeightEquation.value {n : ℕ} (μ : Fin n → ℤ) : WeightEquation n → ℤ
  | .upper _ _ _ => 0
  | .diagonal i => μ i

private theorem weight_vector_descends (μ : Fin n → ℤ) (v : S ⊗[K] W) (hv : v ≠ 0)
    (he : ∀ q : WeightEquation n, cmHarrisMatrixDifferential D C ρ S q.matrix v = (q.value μ : S) • v) :
    ∃ w : ℂ ⊗[K] W, w ≠ 0 ∧
      ∀ q : WeightEquation n, cmHarrisMatrixDifferential D C ρ ℂ q.matrix w = (q.value μ : ℂ) • w := by
  let D₀ (q : WeightEquation n) := cmHarrisMatrixDifferential D C ρ ℂ q.matrix - (q.value μ : ℂ) • LinearMap.id
  let D₁ (q : WeightEquation n) := cmHarrisMatrixDifferential D C ρ S q.matrix - (q.value μ : S) • LinearMap.id
  have hD (q : WeightEquation n) (w : ℂ ⊗[K] W) : D₁ q (constantVector w) = constantVector (D₀ q w) := by
    have H := cmHarrisMatrixDifferential_constantVector D C ρ S (q.matrix : Mat ℂ) w
    have hM : (q.matrix : Mat ℂ).map (algebraMap ℂ S) = (q.matrix : Mat S) := by
      cases q <;> simp only [WeightEquation.matrix, Matrix.map_single, _root_.map_one]
    rw [hM] at H
    simp only [D₁, D₀, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, H, map_sub,
      const_smul S, map_intCast]
  have hv' : ∀ q, D₁ q v = 0 := fun q => sub_eq_zero.mpr (he q)
  obtain ⟨w, hw, hEq⟩ := exists_nonzero_of_constantVector_equations D₀ D₁ hD v hv hv'
  exact ⟨w, hw, fun q => sub_eq_zero.mp (hEq q)⟩

end Descent

section Chart

variable {S₀ S J : Type} [Field S₀] [CharZero S₀] [Algebra K S₀]
  [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S] [IsScalarTower K ℂ S]
  [Algebra S₀ S] [IsScalarTower K S₀ S] [Fintype J] [DecidableEq J]

private theorem splitChart_tangent_change (χ : SplitChart (Gcoeff) S₀ J n) (j : J) (M : Mat S₀) :
    changeCoefficients (A := K ⊗[ℚ] A) (IsScalarTower.toAlgHom K S₀ S) (χ.factorTangent j M) =
      (χ.extend (T := S)).factorTangent j (M.map (algebraMap S₀ S)) := by
  have he : changeCoefficients (IsScalarTower.toAlgHom K S₀ S) (χ.singleLinear j M) =
      (χ.extend (T := S)).singleLinear j (M.map (algebraMap S₀ S)) := by
    apply (χ.extend (T := S)).equiv.injective
    funext q
    rw [χ.extend_changeCoefficients, SplitChart.equiv_singleLinear, SplitChart.equiv_singleLinear]
    by_cases hq : q = j <;> simp [hq]
  rw [SplitChart.factorTangent_apply, SplitChart.factorTangent_apply, map_sub,
    (Gcoeff).changeCoefficients_involution, he]

private theorem transport_tangent_eigenvector (χ : SplitChart (Gcoeff) S₀ J n)
    (j : J) (P : (Mat S)ˣ)
    (hP : ∀ M : Mat S, (χ.extend (T := S)).singleLinear j M =
      cmHarrisCoefficientSupportedMatrix (K := K) D C S ((P : Mat S) * M * (↑P⁻¹ : Mat S)))
    (M : Mat S₀) (m : ℤ) (v : S₀ ⊗[K] W)
    (hX : χ.factorTangent j M + (Gcoeff).baseChange S₀ (χ.factorTangent j M) = algebraMap S₀ (Alg S₀) 0)
    (hv : ρ.tangentDifferential (χ.factorTangent j M) 0 hX v = (m : S₀) • v) :
    let g := cmHarrisCoefficientPointFactor (K := K) D C S P⁻¹
    let w := ρ.act S g (constantVector v)
    cmHarrisMatrixDifferential D C ρ S (M.map (algebraMap S₀ S)) w = (m : S) • w := by
  intro g w
  let f := IsScalarTower.toAlgHom K S₀ S
  let Y := χ.factorTangent j M
  let Z := changeCoefficients f Y
  let M' := M.map (algebraMap S₀ S)
  have hZ : Z + (Gcoeff).baseChange S Z = algebraMap S (Alg S) (f 0) := by
    change changeCoefficients f Y + (Gcoeff).baseChange S (changeCoefficients f Y) = _
    rw [← (Gcoeff).changeCoefficients_involution, ← map_add, hX, changeCoefficients_scalar]
  have hM : Z = cmHarrisCoefficientTangent (K := K) D C S ((P : Mat S) * M' * (↑P⁻¹ : Mat S)) := by
    change changeCoefficients f (χ.factorTangent j M) = _
    rw [splitChart_tangent_change D χ (S := S), SplitChart.factorTangent_apply, cmHarrisCoefficientTangent_apply, hP]
  have hconj : (g.val.1 : Alg S) * Z * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) =
      cmHarrisCoefficientTangent (K := K) D C S M' := by
    rw [hM]
    have he := cmHarrisCoefficientTangent_conj (K := K) D C (S := S) P⁻¹ ((P : Mat S) * M' * (↑P⁻¹ : Mat S))
    dsimp only at he
    rw [he]
    congr 1
    rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  have hext := ρ.tangentDifferential_map f Y 0 hX hZ v
  have hZ0 : Z + (Gcoeff).baseChange S Z = algebraMap S (Alg S) 0 := by simpa only [map_zero] using hZ
  have hZact : ρ.tangentDifferential Z 0 hZ0 (constantVector v) = (m : S) • (constantVector v : S ⊗[K] W) := by
    have h' := ρ.tangentDifferential_congr hZ hZ0 rfl (map_zero f)
    rw [h'] at hext
    change ρ.tangentDifferential Z 0 hZ0 (constantVector v) = _ at hext
    exact hext.trans (by
      change (constantVector (ρ.tangentDifferential Y 0 hX v) : S ⊗[K] W) = _
      rw [hv, const_smul S, map_intCast])
  have hT : (g.val.1 : Alg S) * Z * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S) +
      (Gcoeff).baseChange S ((g.val.1 : Alg S) * Z * ((g.val.1⁻¹ : (Alg S)ˣ) : Alg S)) =
        algebraMap S (Alg S) 0 := by
    rw [hconj]
    exact cmHarrisCoefficientTangent_eqn D C S M'
  have hconjAct := ρ.tangentDifferential_conj g Z 0 hZ0 hT (constantVector v)
  have hconjDiff := ρ.tangentDifferential_congr hT (cmHarrisCoefficientTangent_eqn D C S M') hconj rfl
  rw [hconjDiff, hZact, LinearEquiv.map_smul] at hconjAct
  exact hconjAct

private theorem exists_weight_vector_over_common_field (χ : SplitChart (Gcoeff) S₀ J n)
    (v : S₀ ⊗[K] W) (hv : v ≠ 0) (μ : J → Fin n → ℤ) (m : ℤ)
    (hpair : ∀ j : J, χ.conj j ≠ j)
    (hdiag : ∀ (g : (Gcoeff).Points S₀) (t : J → Fin n → S₀ˣ),
      (∀ j : J, χ.equiv (g.val.1 : Alg S₀) j = Matrix.diagonal (fun a => (t j a : S₀))) →
        ρ.act S₀ g v = ((Points.multiplier (Gcoeff) S₀ g)^m * ∏ j, ∏ a, t j a ^ μ j a : S₀ˣ) • v)
    (hupper : ∀ g : (Gcoeff).Points S₀, Points.multiplier (Gcoeff) S₀ g = 1 →
      (∀ j : J, (χ.equiv (g.val.1 : Alg S₀) j).BlockTriangular id ∧
        ∀ a : Fin n, χ.equiv (g.val.1 : Alg S₀) j a a = 1) → ρ.act S₀ g v = v)
    (hreg : ∀ j : J, StrictAnti (fun a : Fin n => μ j a - μ (χ.conj j) (Fin.rev a))) :
    ∃ w : S ⊗[K] W, w ≠ 0 ∧ ∃ η : Fin n → ℤ, StrictAnti η ∧
      ∀ q : WeightEquation n, cmHarrisMatrixDifferential D C ρ S q.matrix w = (q.value η : S) • w := by
  obtain ⟨j, P, hP⟩ := exists_cmHarrisSupportedMatrix_conjugation D C (χ.extend (T := S))
  let g := cmHarrisCoefficientPointFactor (K := K) D C S P⁻¹
  let w := ρ.act S g (constantVector v)
  have hw : w ≠ 0 := by
    intro h
    apply hv
    apply constantVector_injective (S := S₀) (T := S)
    exact (ρ.act S g).injective (h.trans (map_zero (ρ.act S g)).symm)
  refine ⟨w, hw, fun a => μ j a - μ (χ.conj j) (Fin.rev a), hreg j, ?_⟩
  have hn := Nat.zero_lt_of_lt C.rank_gt_one
  intro q
  cases q with
  | upper i l hil =>
    have H := χ.tangentDifferential_upper ρ hn j (hpair j) v hupper hil
    have H' := transport_tangent_eigenvector D C ρ χ j P hP (Matrix.single i l 1) 0 v (χ.factorTangent_eqn j _)
      (by simpa only [Int.cast_zero, zero_smul] using H)
    simpa only [WeightEquation.matrix, WeightEquation.value, Matrix.map_single, _root_.map_one] using H'
  | diagonal i =>
    have H := χ.tangentDifferential_diagonal ρ hn j (hpair j) v μ m hdiag i
    have H' := transport_tangent_eigenvector D C ρ χ j P hP (Matrix.single i i 1)
      (μ j i - μ (χ.conj j) (Fin.rev i)) v (χ.factorTangent_eqn j _) H
    simpa only [WeightEquation.matrix, WeightEquation.value, Matrix.map_single, _root_.map_one] using H'

end Chart

private theorem exists_weight_vector_at_complex_field
    (hreg : AlgebraInvolution.IsRegularHighestWeight n ρ) :
    ∃ w : ℂ ⊗[K] W, w ≠ 0 ∧ ∃ μ : Fin n → ℤ, StrictAnti μ ∧
      ∀ q : WeightEquation n, cmHarrisMatrixDifferential D C ρ ℂ q.matrix w = (q.value μ : ℂ) • w := by
  classical
  obtain ⟨S₀, _, _, _, J, _, χ, v, μ, m, hpair, hv, hdiag, hupper, hμ⟩ := hreg
  let common := Langlands.GroupScheme.TorusBaseChange.commonExtension K ℂ S₀
  let S := common.carrier
  let : Field S := common.field
  let : Algebra ℂ S := common.leftHom.toAlgebra
  let : Algebra S₀ S := common.rightHom.toAlgebra
  let : Algebra K S := (common.leftHom.comp (algebraMap K ℂ)).toAlgebra
  let : Algebra ℝ S := (common.leftHom.comp Complex.ofRealHom).toAlgebra
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  have : IsScalarTower K ℂ S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℝ ℂ S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K S₀ S := IsScalarTower.of_algebraMap_eq' common.compatible
  obtain ⟨z, hz, η, hη, hEq⟩ := exists_weight_vector_over_common_field D C ρ (S := S) χ v hv μ m
    hpair hdiag hupper hμ
  obtain ⟨w, hw, he⟩ := weight_vector_descends D C ρ η z hz hEq
  exact ⟨w, hw, η, hη, he⟩

/-- The differential of a regular algebraic coefficient has a regular highest weight
vector on the actual distinguished factor of the Harris Lie algebra. -/
theorem hasRegularHighestWeight_cmHarrisRestriction
    (hreg : AlgebraInvolution.IsRegularHighestWeight n ρ)
    (σ : HarrisLieAlgebra n Places →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W))
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ) :
    HasRegularHighestWeight n (σ.comp (harrisDistinguishedLie place)) := by
  classical
  obtain ⟨w, hw, μ, hμ, hEq⟩ := exists_weight_vector_at_complex_field D C ρ hreg
  let π := cmHarrisMatrixDifferential D C ρ ℂ
  have he (Y : sl (Fin n) ℂ) : σ (harrisDistinguishedLie place Y) = π Y.val :=
    cmHarrisDifferential_distinguished_apply D C ρ σ hσ Y
  refine ⟨w, hw, μ, hμ, ?_, ?_⟩
  · intro Y hY
    change σ (harrisDistinguishedLie place Y) w = 0
    rw [he, Matrix.matrix_eq_sum_single Y.val]
    simp only [map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i < j
    · have hrt : π (Matrix.single i j (1 : ℂ)) w = 0 := by
        simpa [π, WeightEquation.matrix, WeightEquation.value] using hEq (.upper i j hij)
      have hs : Matrix.single i j (Y.val i j) = Y.val i j • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, LinearMap.smul_apply, hrt, smul_zero]
    · rw [hY i j (le_of_not_gt hij), Matrix.single_zero, map_zero, LinearMap.zero_apply]
  · intro Y hY
    change σ (harrisDistinguishedLie place Y) w = (∑ i, (μ i : ℂ) * Y.val i i) • w
    have hdiag : Y.val = Matrix.diagonal (fun i => Y.val i i) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ h, hY i j h]
    rw [he]
    conv_lhs => rw [hdiag, ← Matrix.sum_single_eq_diagonal]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    have hi : π (Matrix.single i i (1 : ℂ)) w = (μ i : ℂ) • w := hEq (.diagonal i)
    have hs : Matrix.single i i (Y.val i i) = Y.val i i • Matrix.single i i (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, LinearMap.smul_apply, hi, smul_smul, mul_comm]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
