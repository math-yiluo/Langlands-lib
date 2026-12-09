import Langlands.Analysis.CoordinateGermDifferentialOperators
import Langlands.Representation.RealReductive.UnitaryLieCharacteristicMultipliers

/-!
# Intertwining on germs of weighted Lie orbital integrals

At regular angles the weighted integral defines a linear map from ambient
tests to smooth germs. Quadratic differentiation and multiplication by
characteristic coefficients intertwine on these germs.
-/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Idx" => ι × Fin n
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤

open private contDiff_lieVandermonde iteratedFDeriv_two_diag_eq_fderiv from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial

theorem eventually_injective_unitaryAngles {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a)) :
    ∀ᶠ φ in 𝓝 θ, ∀ i, Injective fun a => φ (i, a) := by
  simp only [Injective, eventually_all]
  intro i a b
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ _ => hab
  · have ho : IsOpen {φ : Angles | φ (i, a) ≠ φ (i, b)} :=
      isOpen_ne_fun (continuous_apply (i, a)) (continuous_apply (i, b))
    have hv : ∀ᶠ φ in 𝓝 θ, φ (i, a) ≠ φ (i, b) := ho.mem_nhds (fun he => hab (hθ i he))
    exact hv.mono fun _ hy he => (hy he).elim

omit [Fintype ι] in
private theorem injective_imaginaryDiagonal {θ : Angles}
    (hθ : ∀ i, Injective fun a => θ (i, a)) (i : ι) :
    Injective fun a => (θ (i, a) : ℂ) * Complex.I := fun _ _ he =>
  hθ i (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))

theorem contDiffAt_unitaryWeightedLieOrbital
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a)) :
    ContDiffAt ℝ ∞ (unitaryWeightedLieOrbital μ F) θ := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  let L : Angles →L[ℝ] A := (torusAngleMap ι n).toContinuousLinearMap
  have hψ : ContDiffAt ℝ ∞ (unitaryLieMatrixOrbitGroupIntegral μ F) (L θ) :=
    (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d
      (injective_imaginaryDiagonal hθ)).1
  exact contDiff_lieVandermonde.contDiffAt.mul (hψ.comp θ L.contDiff.contDiffAt)

private theorem integrable_unitaryLieMatrixConjugation
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a)) :
    Integrable (fun g : G => F (unitaryLieMatrixConjugation g (torusAngleMap ι n θ))) μ := by
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have h := integrable_iteratedFDeriv_unitaryLieMatrixConjugation μ hF hS d
    (injective_imaginaryDiagonal hθ) 0
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => A) ℂ 0
  have he (g : G) : ev (iteratedFDeriv ℝ 0 (F ∘ unitaryLieMatrixConjugation g)
      (fun i => Matrix.diagonal (d i))) =
      F (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) :=
    iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := F ∘ unitaryLieMatrixConjugation g) 0
  exact (ev.integrable_comp h).congr (ae_of_all μ he)

private theorem smooth_test_orbital (μ : Measure G) [IsHaarMeasure μ] (F : Tests) {θ : Angles}
    (hθ : ∀ i, Injective fun a => θ (i, a)) :
    ContDiffAt ℝ ∞ (unitaryWeightedLieOrbital μ F.toFun) θ :=
  contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport hθ

/-- The weighted angular orbital integral as a complex-linear map to the
smooth germs at a regular angle. -/
def unitaryWeightedLieOrbitalGerm (μ : Measure G) [IsHaarMeasure μ] (θ : Angles)
    (hθ : ∀ i, Injective fun a => θ (i, a)) : Tests →ₗ[ℂ] SmoothComplexGerm θ where
  toFun := fun F => SmoothComplexGerm.ofFun (smooth_test_orbital μ F hθ)
  map_add' := fun F H => by
    change SmoothComplexGerm.ofFun (smooth_test_orbital μ (F + H) hθ) =
      SmoothComplexGerm.ofFun ((smooth_test_orbital μ F hθ).add (smooth_test_orbital μ H hθ))
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    filter_upwards [eventually_injective_unitaryAngles hθ] with φ hφ
    let D := torusAngleMap ι n φ
    let L : G → A →L[ℝ] A := unitaryLieMatrixConjugation
    let V := unitaryLieVandermonde φ
    have hF : Integrable (fun g : G => F.toFun (L g D)) μ :=
      integrable_unitaryLieMatrixConjugation μ F.contDiff F.hasCompactSupport hφ
    have hH : Integrable (fun g : G => H.toFun (L g D)) μ :=
      integrable_unitaryLieMatrixConjugation μ H.contDiff H.hasCompactSupport hφ
    change V * (∫ g : G, F.toFun (L g D) + H.toFun (L g D) ∂μ) =
      V * (∫ g : G, F.toFun (L g D) ∂μ) + V * (∫ g : G, H.toFun (L g D) ∂μ)
    rw [integral_add hF hH, mul_add]
  map_smul' := fun c F => by
    have hc : ContDiffAt ℝ ∞ (fun _ : Angles => c) θ := contDiffAt_const
    change SmoothComplexGerm.ofFun (smooth_test_orbital μ (c • F) hθ) =
      SmoothComplexGerm.ofFun (hc.mul (smooth_test_orbital μ F hθ))
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    refine Eventually.of_forall fun φ => ?_
    let D := torusAngleMap ι n φ
    let L : G → A →L[ℝ] A := unitaryLieMatrixConjugation
    let V := unitaryLieVandermonde φ
    change V * (∫ g : G, c * F.toFun (L g D) ∂μ) = c * (V * ∫ g : G, F.toFun (L g D) ∂μ)
    rw [integral_const_mul, mul_left_comm]

@[simp]
theorem eval_unitaryWeightedLieOrbitalGerm
    (μ : Measure G) [IsHaarMeasure μ] {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a)) (F : Tests) :
    SmoothComplexGerm.eval θ (unitaryWeightedLieOrbitalGerm μ θ hθ F) =
      unitaryWeightedLieOrbital μ F.toFun θ := rfl

private theorem ofFun_finset_sum {θ : Angles} {s : Finset Idx} {f : Idx → Angles → ℂ}
    (hf : ∀ k, ContDiffAt ℝ ∞ (f k) θ) :
    SmoothComplexGerm.ofFun (ContDiffAt.sum (fun k _ => hf k) (s := s)) =
      ∑ k ∈ s, SmoothComplexGerm.ofFun (hf k) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih,
      ← SmoothComplexGerm.ofFun_add (hf k) (ContDiffAt.sum (fun j _ => hf j) (s := s))]
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => Finset.sum_insert hk

/-- Quadratic intertwining as an equality of smooth germs. -/
theorem coordinateGermLaplacian_unitaryWeightedLieOrbitalGerm
    (μ : Measure G) [IsHaarMeasure μ] {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a)) (F : Tests) :
    coordinateGermLaplacian θ (unitaryWeightedLieOrbitalGerm μ θ hθ F) =
      unitaryWeightedLieOrbitalGerm μ θ hθ (unitaryLieTraceLaplacianTest p F) := by
  let Φ := unitaryWeightedLieOrbital μ F.toFun
  let e (k : Idx) : Angles := Pi.single k 1
  let f (k : Idx) (y : Angles) := fderiv ℝ (fun z => fderiv ℝ Φ z (e k)) y (e k)
  have hf (k : Idx) : ContDiffAt ℝ ∞ (f k) θ :=
    SmoothComplexGerm.contDiffAt_directionalDerivative
      (SmoothComplexGerm.contDiffAt_directionalDerivative (smooth_test_orbital μ F hθ) (e k)) (e k)
  have ht (k : Idx) :
      (coordinateGermDerivative θ k ^ 2) (unitaryWeightedLieOrbitalGerm μ θ hθ F) =
        SmoothComplexGerm.ofFun (hf k) := by
    rw [pow_two, Module.End.mul_apply]
    let b (k : Idx) : Angles := by
      letI : DecidableEq Idx := Classical.decEq Idx
      exact Pi.single k 1
    have hb : b k = e k := by
      funext a
      by_cases h : a = k <;> simp [b, e, h]
    have hd : coordinateGermDerivative θ k =
        (SmoothComplexGerm.directionalDerivative θ (e k)).toLinearMap :=
      congrArg (fun v => (SmoothComplexGerm.directionalDerivative θ v).toLinearMap) hb
    rw [hd]
    rfl
  let T : Module.End ℂ (SmoothComplexGerm θ) →ₗ[ℂ] SmoothComplexGerm θ :=
    LinearMap.applyₗ (R := ℂ) (unitaryWeightedLieOrbitalGerm μ θ hθ F)
  calc
    _ = ∑ k : Idx, (coordinateGermDerivative θ k ^ 2) (unitaryWeightedLieOrbitalGerm μ θ hθ F) :=
      _root_.map_sum T _ _
    _ = SmoothComplexGerm.ofFun (ContDiffAt.sum (fun k _ => hf k) (s := Finset.univ)) :=
      (Finset.sum_congr rfl fun k _ => ht k).trans (ofFun_finset_sum hf).symm
    _ = _ := by
      change SmoothComplexGerm.ofFun _ = SmoothComplexGerm.ofFun
        (smooth_test_orbital μ (unitaryLieTraceLaplacianTest p F) hθ)
      apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      filter_upwards [eventually_injective_unitaryAngles hθ] with φ hφ
      change (∑ k : Idx, f k φ) =
        unitaryWeightedLieOrbital μ (unitaryLieTraceLaplacianTest p F).toFun φ
      refine Eq.trans ?_ (unitaryAngleLaplacian_weightedLieOrbital_test μ F φ hφ)
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (iteratedFDeriv_two_diag_eq_fderiv (smooth_test_orbital μ F hφ) (e k)).symm

private theorem coordinateGerm_aeval_val (θ : Angles) (P : MvPolynomial Idx ℂ) :
    (MvPolynomial.aeval (coordinateGerm θ) P : SmoothComplexGerm θ).val =
      ((fun y : Angles => MvPolynomial.eval (fun k => (y k : ℂ)) P) : Germ (𝓝 θ) ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add P Q hP hQ =>
    simp only [map_add, Subring.coe_add, hP, hQ, ← Germ.coe_add]
    rfl
  | mul_X P j hP =>
    simp only [map_mul, Subring.coe_mul, hP, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      coordinateGerm, SmoothComplexGerm.ofFun, ← Germ.coe_mul]
    rfl

/-- The Cartan characteristic polynomial symbols in product angle coordinates. -/
def unitaryCartanCoeffSymbol (i : ι) (k : ℕ) : MvPolynomial Idx ℂ :=
  MvPolynomial.rename (fun v : Sigma fun _ : ι => Fin n => (v.1, v.2))
    ((unitaryBlockCartanCharpoly ℂ (fun _ : ι => n) i).coeff k)

/-- Characteristic-coefficient multiplication intertwines on the
weighted orbital germs. -/
theorem coordinateGermMultiplication_unitaryWeightedLieOrbitalGerm
    (μ : Measure G) [IsHaarMeasure μ] {θ : Angles} (hθ : ∀ i, Injective fun a => θ (i, a))
    (i : ι) (k : ℕ) (F : Tests) :
    coordinateGermMultiplication θ (unitaryCartanCoeffSymbol i k)
      (unitaryWeightedLieOrbitalGerm μ θ hθ F) =
      unitaryWeightedLieOrbitalGerm μ θ hθ (unitaryLieCharpolyMultiplierTest i k F) := by
  let P : MvPolynomial Idx ℂ := unitaryCartanCoeffSymbol i k
  change MvPolynomial.aeval (coordinateGerm θ) P * unitaryWeightedLieOrbitalGerm μ θ hθ F =
    unitaryWeightedLieOrbitalGerm μ θ hθ (unitaryLieCharpolyMultiplierTest i k F)
  apply Subtype.ext
  rw [Subring.coe_mul, coordinateGerm_aeval_val]
  change (↑(fun y : Angles => MvPolynomial.eval (fun j => (y j : ℂ)) P) : Germ (𝓝 θ) ℂ) *
    ↑(unitaryWeightedLieOrbital μ F.toFun) =
      ↑(unitaryWeightedLieOrbital μ (unitaryLieCharpolyMultiplierTest i k F).toFun)
  rw [← Germ.coe_mul, Germ.coe_eq]
  refine Eventually.of_forall fun φ => ?_
  change MvPolynomial.eval (fun j => (φ j : ℂ)) P * unitaryWeightedLieOrbital μ F.toFun φ = _
  refine Eq.trans ?_ (unitaryWeightedLieOrbital_charpolyMultiplierTest μ i k F φ).symm
  rw [unitaryLieCharpolyCoeff_torusAngleMap]
  dsimp only [P, unitaryCartanCoeffSymbol]
  rw [MvPolynomial.eval_rename]
  rfl

end

end Langlands.RealReductive
