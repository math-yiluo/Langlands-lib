import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TraceSymbol

/-! # The trace Casimir on functions of characteristic coefficients -/

noncomputable section

open Function Langlands.LinearLieGroup
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "val" => unitaryMatrices ι n p
local notation "V" => ι → Fin n → ℂ
local notation "K" => (ι × Fin n) × Bool
local notation "W" => K → ℝ
local notation "J" => (ι × Fin n × Fin n) × Bool
local notation "D[" d "]" => leftInvariantDeriv (direction p d.1 d.2 : A)

private def component : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

private def realify : V →L[ℝ] W :=
  ContinuousLinearMap.pi fun a =>
    let e : V →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.proj a.1.1
    let f : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj a.1.2
    (component a.2).comp (f.comp e)

private def complexify : W →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj ((i, k), false)).prod
        (ContinuousLinearMap.proj ((i, k), true)))

omit [Fintype ι] [DecidableEq ι] in
private theorem complexify_realify (z : V) : complexify (realify z) = z := by
  funext i k
  exact Complex.equivRealProdCLM.symm_apply_apply (z i k)

private def realPowerCoordinates : A → W := realify ∘ matrixPowerCoordinates

omit [DecidableEq ι] in
private theorem contDiff_realPowerCoordinates :
    ContDiff ℝ ∞ (realPowerCoordinates (ι := ι) (n := n)) :=
  (realify (ι := ι) (n := n)).contDiff.comp contDiff_matrixPowerCoordinates

private def powerArgument (c : V) : W := realify (powerSumCoordinates c)

private def powerLift (φ : V → ℂ) : W → ℂ :=
  φ ∘ (coefficientsFromPowerSums ∘ complexify)

omit [Fintype ι] [DecidableEq ι] in
private theorem recover_powerArgument (c : V) :
    coefficientsFromPowerSums (complexify (powerArgument c)) = c := by
  rw [powerArgument, complexify_realify, coefficientsFromPowerSums_powerSumCoordinates]

omit [DecidableEq ι] in
private theorem contDiff_powerLift {φ : V → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (powerLift φ) :=
  hφ.comp (contDiff_coefficientsFromPowerSums.comp (complexify (ι := ι) (n := n)).contDiff)

private def realDrift (c : V) : W :=
  fun a => component a.2 (tracePowerDrift a.1.1 ((a.1.2 : ℕ) + 1) c)

omit [DecidableEq ι] in
private theorem contDiff_realDrift : ContDiff ℝ ∞ (realDrift (ι := ι) (n := n)) :=
  contDiff_pi.2 fun a => (component a.2).contDiff.comp (contDiff_tracePowerDrift _ _)

private def productComponent (r s : Bool) : ℂ × ℂ →L[ℝ] ℝ :=
  let re₁ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let im₁ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let re₂ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let im₂ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (2 : ℝ)⁻¹ • match r, s with
    | false, false => re₁ + re₂
    | false, true => im₁ - im₂
    | true, false => im₁ + im₂
    | true, true => re₂ - re₁

private theorem productComponent_apply (r s : Bool) (u v : ℂ) :
    productComponent r s (u * v, u * starRingEnd ℂ v) = component r u * component s v := by
  cases r <;> cases s <;>
    simp [productComponent, component, Complex.mul_re, Complex.mul_im] <;> ring

private def realSymbol (a b : K) (c : V) : ℝ :=
  productComponent a.2 b.2
    (tracePowerSymbol a.1.1 b.1.1 ((a.1.2 : ℕ) + 1) ((b.1.2 : ℕ) + 1) c,
      tracePowerConjugateSymbol a.1.1 b.1.1 ((a.1.2 : ℕ) + 1) ((b.1.2 : ℕ) + 1) c)

private theorem contDiff_realSymbol (a b : K) : ContDiff ℝ ∞ (realSymbol a b) :=
  (productComponent a.2 b.2).contDiff.comp
    ((contDiff_tracePowerSymbol _ _ _ _).prodMk (contDiff_tracePowerConjugateSymbol _ _ _ _))

omit [DecidableEq ι] in
private theorem deriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : A) (L : E →L[ℝ] F)
    {Y : A → E} (hY : ContDiff ℝ ∞ Y) (M : A) :
    leftInvariantDeriv X (L ∘ Y) M = L (leftInvariantDeriv X Y M) := by
  unfold leftInvariantDeriv
  rw [(L.hasFDerivAt.comp M (hY.differentiable (by simp) M).hasFDerivAt).fderiv]
  rfl

omit [DecidableEq ι] in
private theorem deriv_realPower (X : A) (M : A) (a : K) :
    leftInvariantDeriv X realPowerCoordinates M a =
      component a.2 (leftInvariantDeriv X (tracePower a.1.1 ((a.1.2 : ℕ) + 1)) M) := by
  change (ContinuousLinearMap.proj a : W →L[ℝ] ℝ)
    (leftInvariantDeriv X realPowerCoordinates M) = _
  rw [← deriv_clm_comp X _ contDiff_realPowerCoordinates]
  exact deriv_clm_comp X _ (contDiff_tracePower _ _) M

omit [DecidableEq ι] in
private theorem square_realPower (X : A) (M : A) (a : K) :
    leftInvariantDeriv X (leftInvariantDeriv X realPowerCoordinates) M a =
      component a.2 (leftInvariantDeriv X
        (leftInvariantDeriv X (tracePower a.1.1 ((a.1.2 : ℕ) + 1))) M) := by
  change (ContinuousLinearMap.proj a : W →L[ℝ] ℝ)
    (leftInvariantDeriv X (leftInvariantDeriv X realPowerCoordinates) M) = _
  rw [← deriv_clm_comp X _ (contDiff_leftInvariantDeriv X contDiff_realPowerCoordinates)]
  have he : (ContinuousLinearMap.proj a : W →L[ℝ] ℝ) ∘
      leftInvariantDeriv X realPowerCoordinates =
      component a.2 ∘ leftInvariantDeriv X (tracePower a.1.1 ((a.1.2 : ℕ) + 1)) :=
    funext fun N => deriv_realPower X N a
  rw [he, deriv_clm_comp X _ (contDiff_leftInvariantDeriv X (contDiff_tracePower _ _))]

private theorem sum_square_realPower (M : A) :
    (∑ d : J, squareWeight p d.1 • D[d] (D[d] realPowerCoordinates) M) =
      realDrift (characteristicCoordinates M) := by
  funext a
  change (ContinuousLinearMap.proj a : W →L[ℝ] ℝ)
    (∑ d : J, squareWeight p d.1 • D[d] (D[d] realPowerCoordinates) M) = _
  calc
    _ = component a.2 (operator p (tracePower a.1.1 ((a.1.2 : ℕ) + 1)) M) := by
      simp only [operator, map_sum, map_smul, ContinuousLinearMap.proj_apply, square_realPower]
    _ = _ := by rw [operator_tracePower_eq_drift]; rfl

private theorem sum_product_realPower (a b : K) (g : G) :
    ∑ d : J, squareWeight p d.1 •
        (D[d] realPowerCoordinates (val g) a * D[d] realPowerCoordinates (val g) b) =
      realSymbol a b (characteristicCoordinates (val g)) := by
  let u (d : J) := D[d] (tracePower a.1.1 ((a.1.2 : ℕ) + 1)) (val g)
  let v (d : J) := D[d] (tracePower b.1.1 ((b.1.2 : ℕ) + 1)) (val g)
  let η (d : J) : ℂ × ℂ := (u d * v d, u d * starRingEnd ℂ (v d))
  have hp :
      (∑ d : J, squareWeight p d.1 • η d) =
        (tracePowerSymbol a.1.1 b.1.1 ((a.1.2 : ℕ) + 1) ((b.1.2 : ℕ) + 1)
            (characteristicCoordinates (val g)),
          tracePowerConjugateSymbol a.1.1 b.1.1 ((a.1.2 : ℕ) + 1) ((b.1.2 : ℕ) + 1)
            (characteristicCoordinates (val g))) := by
    apply Prod.ext
    · change ContinuousLinearMap.fst ℝ ℂ ℂ (∑ d : J, squareWeight p d.1 • η d) = _
      simp only [map_sum, map_smul]
      exact sum_tracePower_deriv_mul p _ _ _ _ (val g)
    · change ContinuousLinearMap.snd ℝ ℂ ℂ (∑ d : J, squareWeight p d.1 • η d) = _
      simp only [map_sum, map_smul]
      exact sum_tracePower_deriv_mul_conj p _ _ _ _ g
  calc
    _ = ∑ d : J, squareWeight p d.1 • productComponent a.2 b.2 (η d) := by
      simp only [deriv_realPower, η, productComponent_apply, u, v]
    _ = productComponent a.2 b.2 (∑ d : J, squareWeight p d.1 • η d) := by
      simp only [map_sum, map_smul]
    _ = _ := by rw [hp]; rfl

omit [DecidableEq ι] in
private theorem square_comp {Y : A → W} {H : W → ℂ} (hY : ContDiff ℝ ∞ Y)
    (hH : ContDiff ℝ ∞ H) (X M : A) :
    leftInvariantDeriv X (leftInvariantDeriv X (H ∘ Y)) M =
      fderiv ℝ H (Y M) (leftInvariantDeriv X (leftInvariantDeriv X Y) M) +
        fderiv ℝ (fderiv ℝ H) (Y M) (leftInvariantDeriv X Y M) (leftInvariantDeriv X Y M) := by
  have he : leftInvariantDeriv X (H ∘ Y) =
      fun N => fderiv ℝ H (Y N) (leftInvariantDeriv X Y N) := by
    funext N
    unfold leftInvariantDeriv
    rw [fderiv_comp N (hH.differentiable (by simp) _) (hY.differentiable (by simp) _)]
    rfl
  have hDH := hH.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  rw [he]
  change fderiv ℝ (fun N => ((fderiv ℝ H ∘ Y) N) (leftInvariantDeriv X Y N)) M (M * X) = _
  rw [fderiv_clm_apply ((hDH.comp hY).differentiable (by simp) M)
    ((contDiff_leftInvariantDeriv X hY).differentiable (by simp) M),
    fderiv_comp M (hDH.differentiable (by simp) _) (hY.differentiable (by simp) _)]
  rfl

private def coordinateUnit (a : K) : W := Pi.single a 1

private theorem hessian_in_coordinates (B : W →L[ℝ] W →L[ℝ] ℂ) (u : W) :
    B u u = ∑ a : K, ∑ b : K, (u a * u b) • B (coordinateUnit a) (coordinateUnit b) := by
  have hu : (∑ a : K, u a • coordinateUnit a) = u := by
    funext a
    simp [Finset.sum_apply, coordinateUnit, Pi.single_apply]
  calc
    _ = B (∑ a : K, u a • coordinateUnit a) (∑ b : K, u b • coordinateUnit b) := by rw [hu]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]

private theorem sum_hessian_in_coordinates (B : W →L[ℝ] W →L[ℝ] ℂ) (u : J → W) :
    ∑ d : J, squareWeight p d.1 • B (u d) (u d) =
      ∑ a : K, ∑ b : K, (∑ d : J, squareWeight p d.1 • (u d a * u d b)) •
        B (coordinateUnit a) (coordinateUnit b) := by
  simp_rw [hessian_in_coordinates, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul, smul_eq_mul]

/-- The operator on smooth functions of the lower characteristic coefficients. -/
def operatorOnCoefficients (φ : V → ℂ) (c : V) : ℂ :=
  let H := powerLift φ
  let y := powerArgument c
  fderiv ℝ H y (realDrift c) +
    ∑ a : K, ∑ b : K, realSymbol a b c •
      fderiv ℝ (fderiv ℝ H) y (coordinateUnit a) (coordinateUnit b)

theorem contDiff_operatorOnCoefficients {φ : V → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (operatorOnCoefficients φ) := by
  have hH := contDiff_powerLift hφ
  have hy : ContDiff ℝ ∞ (powerArgument (ι := ι) (n := n)) :=
    (realify (ι := ι) (n := n)).contDiff.comp contDiff_powerSumCoordinates
  have hDH := hH.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  have hDDH := hDH.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  unfold operatorOnCoefficients
  apply ContDiff.add ((hDH.comp hy).clm_apply contDiff_realDrift)
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    (contDiff_realSymbol a b).smul
      (((hDDH.comp hy).clm_apply contDiff_const).clm_apply contDiff_const)

theorem tsupport_operatorOnCoefficients_subset (φ : V → ℂ) :
    tsupport (operatorOnCoefficients φ) ⊆ tsupport φ := by
  have hC := contDiff_coefficientsFromPowerSums (ι := ι) (n := n)
  have hY := hC.continuous.comp (complexify (ι := ι) (n := n)).continuous
  refine closure_minimal ?_ isClosed_closure
  intro c hc
  by_contra hn
  have he : powerArgument c ∉ tsupport (powerLift φ) := by
    intro hc'
    have h := tsupport_comp_subset_preimage φ hY hc'
    exact hn (recover_powerArgument c ▸ h)
  have hd := fderiv_of_notMem_tsupport ℝ he
  have hdd := fderiv_of_notMem_tsupport ℝ (fun h => he (tsupport_fderiv_subset ℝ h))
  exact hc (by simp [operatorOnCoefficients, hd, hdd])

/-- Restriction to the unitary group intertwines the ambient operator with the coefficient operator. -/
theorem operator_comp_characteristicCoordinates (φ : V → ℂ) (hφ : ContDiff ℝ ∞ φ) (g : G) :
    operator p (φ ∘ characteristicCoordinates) (val g) =
      operatorOnCoefficients φ (characteristicCoordinates (val g)) := by
  let H := powerLift φ
  let M := val g
  let Y : A → W := realPowerCoordinates
  have he (N : A) : Y N = powerArgument (characteristicCoordinates N) := by
    change realify (matrixPowerCoordinates N) = realify (powerSumCoordinates _)
    rw [powerSumCoordinates_characteristicCoordinates]
  have hf : φ ∘ characteristicCoordinates = H ∘ Y := by
    funext N
    change φ (characteristicCoordinates N) = φ (coefficientsFromPowerSums (complexify (Y N)))
    rw [he, recover_powerArgument]
  let v (d : J) := D[d] Y M
  let l := fderiv ℝ H (Y M)
  let B := fderiv ℝ (fderiv ℝ H) (Y M)
  have hd (d : J) : D[d] (D[d] (H ∘ Y)) M = l (D[d] (D[d] Y) M) + B (v d) (v d) :=
    square_comp contDiff_realPowerCoordinates (contDiff_powerLift hφ) _ M
  rw [hf]
  change (∑ d : J, squareWeight p d.1 • D[d] (D[d] (H ∘ Y)) M) = _
  simp only [hd, smul_add, Finset.sum_add_distrib, ← map_smul l, ← map_sum l,
    sum_hessian_in_coordinates p B v]
  change l (∑ d : J, squareWeight p d.1 • D[d] (D[d] realPowerCoordinates) M) +
    ∑ a : K, ∑ b : K,
      (∑ d : J, squareWeight p d.1 •
        (D[d] realPowerCoordinates M a * D[d] realPowerCoordinates M b)) •
        B (coordinateUnit a) (coordinateUnit b) = _
  rw [sum_square_realPower p]
  simp only [M, sum_product_realPower p]
  simp only [l, B, he, H, M, operatorOnCoefficients]

end Langlands.RealReductive.UnitaryCasimir
