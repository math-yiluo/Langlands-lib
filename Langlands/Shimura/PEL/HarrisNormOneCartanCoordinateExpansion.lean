import Langlands.Analysis.CoordinateODEExpansion
import Langlands.Shimura.PEL.HarrisNormOneCartanLineEquations
import Langlands.Shimura.PEL.HarrisNormOneCoefficientIntegrabilityStrictReduction
import Langlands.Shimura.Unitary.HarrisWeylEigenvalueGaps
import Batteries.Tactic.OpenPrivate

/-! # Exponential-polynomial expansions of norm-one Cartan character profiles -/

noncomputable section

open Algebra Filter MeasureTheory NumberField
open Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm Langlands.Archimedean
open Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gᵣ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "η(" a ")" => subspaceParameterProduct I₁ (G := G₁) S(a)
local notation "ρ" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneConjugatedLieEquiv D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing


open Langlands.BaseChange Langlands.GeneralLinear Langlands.Analysis.PolyExpLimit
open private conjugated_slice_coordinates from Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice
open private compactPhasePairs from Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel

private theorem norm_det_point (g : G₁) (v : I) : ‖(pointMatrices D C g.val v).det‖ = 1 := by
  let X := pointMatrices D C g.val v
  let J := signatureMatrix n (if v = C.distinguished then n - 1 else n)
  let a : ℝ := multiplier σ g.val
  have hsim : X * (J * star X * J) = (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg (fun B : I → Matrix (Fin n) (Fin n) ℂ => B v)
      (pointMatrices_similitude D C g.val)
    simp only [Algebra.algebraMap_eq_smul_one, Pi.mul_apply, Pi.smul_apply, Pi.one_apply] at h
    exact h
  have hJ : J * J = 1 := signatureMatrix_sq n _
  have hj : ‖J.det‖ * ‖J.det‖ = 1 := by
    simpa only [Matrix.det_mul, norm_mul, Matrix.det_one, norm_one] using
      congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => ‖B.det‖) hJ
  have ha : ‖(a : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_multiplier_normOne D g
  have hd := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => ‖B.det‖) hsim
  simp only [Matrix.det_mul, norm_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    norm_star, Matrix.det_smul, norm_pow, ha, one_pow, Matrix.det_one, mul_one] at hd
  have hsq : ‖X.det‖ * ‖X.det‖ = 1 := by
    calc
      _ = (‖X.det‖ * ‖X.det‖) * (‖J.det‖ * ‖J.det‖) := by rw [hj, mul_one]
      _ = 1 := by rw [← hd]; ring
  nlinarith [norm_nonneg X.det]

private theorem norm_det_vandermonde (z : Fin n → ℂ) :
    ‖(Matrix.vandermonde z).det‖ = harrisCompactPhaseGapProduct z := by
  simp only [Matrix.det_vandermonde, norm_prod, harrisCompactPhaseGapProduct, compactPhasePairs,
    Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by rw [norm_sub_rev (z j) (z i)]

private theorem sqrt_discriminant_of_diagonalization (g : G₁) (s : Mˣ)
    (z : I → Fin n → ℂ) (hz : ρ s g = fun v => Matrix.diagonal (z v)) :
    Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) =
      ‖∏ v, (Matrix.vandermonde (z v)).det‖ := by
  classical
  rw [harrisAbsoluteWeylDiscriminant, Real.sqrt_prod _ (fun _ _ => norm_nonneg _), norm_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  let q := MulEquiv.piUnits s v
  let G := pointMatrixUnitAt D C g.val v
  let T := q * G * q⁻¹
  have hT : T.val = Matrix.diagonal (z v) := by
    rw [normOneConjugatedMatrixRealization_apply] at hz
    exact congrFun hz v
  have hd : T.val.det = G.val.det := by
    change (q.val * G.val * (q⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val).det = G.val.det
    simp only [Matrix.det_mul]
    rw [mul_comm q.val.det, mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one, mul_one]
  have hzn (i : Fin n) : z v i ≠ 0 := by
    have h := (Matrix.isUnits_det_units T).ne_zero
    rw [hT, Matrix.det_diagonal] at h
    exact fun hi => h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let u (i : Fin n) := Units.mk0 (z v i) (hzn i)
  have hunit : T = Iwasawa.diagonalUnits u := Units.ext (by
    rw [hT, Iwasawa.diagonalUnits_val]
    rfl)
  have hprod : ∏ i, ‖(u i : ℂ)‖ = 1 := by
    change ∏ i, ‖z v i‖ = 1
    rw [← norm_prod, ← Matrix.det_diagonal, ← hT, hd]
    exact norm_det_point D C g v
  rw [← weylDiscriminant_conj q G, show q * G * q⁻¹ = T from rfl, hunit,
    harrisDiagonalWeylEigenvalueGaps n u hprod, norm_det_vandermonde]
  rfl

/-- The norm of the complex Vandermonde profile is the discriminant-weighted character. -/
theorem norm_harrisNormOneCartanCharacterProfile (Θ : Gᵣ → ℂ) (a : G₁) (s : Mˣ)
    (c : I → Fin n → ℂ) (ha : ρ s a = fun v => Matrix.diagonal (c v))
    (hc : ∀ v, Function.Injective (c v)) (y : S(a)) :
    ‖harrisNormOneCartanCharacterProfile D C Θ a s c y‖ =
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C (a * η(a) y).val) *
        ‖Θ (a * η(a) y).val‖ := by
  let z (v : I) (i : Fin n) :=
    matrixSliceCoordinate (matrixSliceWeight (e s) (η(a)) v i) (c v i) y
  have hz : ρ s (a * η(a) y) = fun v => Matrix.diagonal (z v) :=
    conjugated_slice_coordinates D C a s c ha hc y
  rw [sqrt_discriminant_of_diagonalization D C _ s z hz]
  exact norm_mul _ _

private theorem update_eq_line {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    Function.update x i t = Function.update x i 0 + t • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- The weighted character on every open connected regular subset of an affine
parameter plane has a product exponential-polynomial expansion. -/
def HarrisNormOneCartanCoordinateExpansionStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ),
      (ρ s a = fun v => Matrix.diagonal (c v)) → (∀ v, Function.Injective (c v)) →
      ∀ (m : ℕ) (y : S(a)) (L : (Fin m → ℝ) →ₗ[ℝ] S(a)),
        ∃ (N : Fin m → ℕ) (r : Fin m → ℕ → ℂ),
          ∀ U : Set (Fin m → ℝ), IsOpen U → IsPreconnected U →
            (∀ x ∈ U, IsRegularSemisimple D C (a * η(a) (y + L x)).val) →
            ∃ b : (∀ i, Fin (N i)) → ℂ, U.EqOn
              (fun x => harrisNormOneCartanCharacterProfile D C Θ a s c (y + L x))
              (fun x => ∑ v, b v * ∏ i, mono (r i) (v i) (x i))

theorem harrisNormOneCartanCoordinateExpansion :
    HarrisNormOneCartanCoordinateExpansionStatement.{u,v,w,h} D C := by
  classical
  intro χ μ hμ P Θ hP hPχ hΘ a s c ha hc m y L
  choose p hp heq using fun i : Fin m =>
    harrisNormOneCartanLineEquations D C χ μ hμ P Θ hP hPχ hΘ a s c ha hc (L (Pi.single i 1))
  obtain ⟨r, _, hR⟩ := coordinateODEExpansion m p hp
  refine ⟨fun i => (p i).natDegree, r, fun U hU hconn hreg => ?_⟩
  apply hR U hU hconn
  intro x i t ht
  have hx (q : ℝ) : y + L (Function.update x i q) =
      (y + L (Function.update x i 0)) + q • L (Pi.single i 1) := by
    rw [update_eq_line, map_add, map_smul, add_assoc]
  have h := heq i (y + L (Function.update x i 0)) t (by
    rw [← hx]
    exact hreg _ ht)
  have hf :
      (fun q : ℝ => harrisNormOneCartanCharacterProfile D C Θ a s c
        ((y + L (Function.update x i 0)) + q • L (Pi.single i 1))) =
      (fun q : ℝ => harrisNormOneCartanCharacterProfile D C Θ a s c
        (y + L (Function.update x i q))) :=
    funext fun q => congrArg (harrisNormOneCartanCharacterProfile D C Θ a s c) (hx q).symm
  dsimp only at h
  rwa [hf] at h

end Langlands.Shimura.KottwitzReal
