import Langlands.Shimura.PEL.HarrisTaylorCMFullOriginSmooth
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientUnitaryDifferential
import Langlands.Shimura.PEL.HarrisTaylorCMCochainForms
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof

/-! # Smoothness of the inverse coefficient action in real algebra coordinates -/

noncomputable section

open NumberField _root_.Algebra TopologicalSpace Set
open scoped BigOperators Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "ν" => (harrisArchimedeanInvolution (r + 1) I d).multiplier
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "σ" => D.rationalInvolution
local notation "σK" => (σ).baseChange K
local notation "G" => (σ).Points ℝ
local notation "B" => ℝ ⊗[ℚ] A
local notation "BK" => K ⊗[ℚ] A
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "ρℝ" => cmHarrisRealCoefficientRep D C ρ

local instance cmHarrisFullCoefficientFintypeEmb : Fintype I := Fintype.ofFinite I

attribute [local instance high] harrisMatrixTupleNormTopology

omit [NumberField K] in
private theorem contDiffOn_aeval_coordinates {ι : Type} {m : ℕ} {O : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → ι → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (fun x => f x i) O)
    (p : MvPolynomial ι K) : ContDiffOn ℝ ∞ (fun x => MvPolynomial.aeval (f x) p) O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using (contDiffOn_const (c := algebraMap K ℂ a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [_root_.map_mul, MvPolynomial.aeval_X] using hp.mul (hf i)

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem exists_smoothSpecialization {ι : Type} [Fintype ι] (b : Module.Basis ι K BK)
    {m : ℕ} {O : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → SimilitudeVariable ι → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun x => f x i) O) (w : (σK).similitudeCoordinateRing b ⊗[K] W) :
    ∃ F : (Fin m → ℝ) → Vc, ContDiffOn ℝ ∞ F O ∧
      ∀ (z : ((σK).baseChange ℂ).similitudes) x, f x = (σK).similitudeValues b z →
        F x = e (((σK).similitudeHom b z).toLinearMap.rTensor W w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a w =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K ((σK).similitudeIdeal b) a
    refine ⟨fun x => MvPolynomial.aeval (f x) p • e ((1 : ℂ) ⊗ₜ[K] w),
      (contDiffOn_aeval_coordinates hf p).smul contDiffOn_const, ?_⟩
    intro z x hx
    change MvPolynomial.aeval (f x) p • e ((1 : ℂ) ⊗ₜ[K] w) = _
    rw [hx, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    change _ = e (((σK).similitudeHom b z ((σK).similitudeQuotient b p)) ⊗ₜ[K] w)
    rw [similitudeHom_quotient, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add w w' hw hw' =>
    obtain ⟨F, hF, h⟩ := hw
    obtain ⟨F', hF', h'⟩ := hw'
    refine ⟨fun x => F x + F' x, hF.add hF', ?_⟩
    intro z x hx
    change F x + F' x = _
    rw [h z x hx, h' z x hx, map_add, map_add]

local notation "φ" => (Algebra.ofId ℝ ℂ).restrictScalars ℚ
local notation "J" => baseChangeTowerEquiv ℚ K ℂ A

private def coefficientPointCoordinate {ι : Type} (b : Module.Basis ι K BK) (i : ι) :
    B →ₗ[ℝ] ℂ where
  toFun x := (Algebra.TensorProduct.basis ℂ b).coord i (J (changeCoefficients φ x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change (Algebra.TensorProduct.basis ℂ b).coord i (J (changeCoefficients φ (a • x))) = _
    rw [Algebra.smul_def a x, _root_.map_mul, changeCoefficients_scalar, ← Algebra.smul_def, map_smul, map_smul]
    rfl

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem inverse_realElement (x : G) :
    (x⁻¹).realElement = (multiplier ((σ).baseChange ℝ) x : ℝ)⁻¹ • (σ).baseChange ℝ x.realElement := by
  have hx := ((σ).baseChange ℝ).mem_similitudes_iff x.val |>.mp x.2
  change x.realElement * (σ).baseChange ℝ x.realElement = algebraMap ℝ B (multiplier ((σ).baseChange ℝ) x : ℝ) at hx
  have h : (multiplier ((σ).baseChange ℝ) x : ℝ)⁻¹ • algebraMap ℝ B (multiplier ((σ).baseChange ℝ) x : ℝ) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (multiplier ((σ).baseChange ℝ) x).ne_zero, one_smul]
  change ((x.val.1⁻¹ : Bˣ) : B) = _
  calc
    _ = ((x.val.1⁻¹ : Bˣ) : B) * 1 := (mul_one _).symm
    _ = ((x.val.1⁻¹ : Bˣ) : B) * (x.realElement * ((multiplier ((σ).baseChange ℝ) x : ℝ)⁻¹ • (σ).baseChange ℝ x.realElement)) := by
      rw [mul_smul_comm, hx, h]
    _ = _ := by rw [← mul_assoc, show ((x.val.1⁻¹ : Bˣ) : B) * x.realElement = 1 from Units.inv_mul _, one_mul]

omit [IsCMField F] in
include C in
/-- The inverse coefficient action on a pure coefficient has a smooth extension in the real
algebra coordinates on the open set where the ambient multiplier is nonzero. -/
theorem cmHarrisFullInverseCoefficient_local {m : ℕ} (c : B ≃ₗ[ℝ] (Fin m → ℝ)) :
    ∃ O : Set (Fin m → ℝ), IsOpen O ∧ (∀ x : G, c x.realElement ∈ O) ∧
      ∀ w : W, ∃ f : (Fin m → ℝ) → Vc, ContDiffOn ℝ ∞ f O ∧
        ∀ x : G, e (D.coefficientRepresentation ρ x⁻¹ ((1 : ℂ) ⊗ₜ[K] w)) = f (c x.realElement) := by
  let b := Module.finBasis K BK
  let μ : (Fin m → ℝ) → ℝ := cmHarrisFullMatrixMultiplier D C ∘
    (D.realMatrixEquiv C).toLinearMap.comp c.symm.toLinearMap
  have hμ : ContDiff ℝ ∞ μ := (contDiff_cmHarrisFullMatrixMultiplier D C).comp
    ((D.realMatrixEquiv C).toLinearMap.comp c.symm.toLinearMap).toContinuousLinearMap.contDiff
  have hμx (x : G) : μ (c x.realElement) = (multiplier ((σ).baseChange ℝ) x : ℝ) := by
    change cmHarrisFullMatrixMultiplier D C (D.realMatrixEquiv C (c.symm (c x.realElement))) = _
    rw [c.symm_apply_apply]
    exact (cmHarrisFullMatrixMultiplier_apply D C (chart x)).trans
      (congrArg Units.val (C.realSimilitudesEquiv_multiplier D.totallyRealBasis x))
  let O := {y | μ y ≠ 0}
  let iota := AlgebraInvolution.linear ((σ).baseChange ℝ)
  let l i := coefficientPointCoordinate (A := A) b i
  let f (y : Fin m → ℝ) : SimilitudeVariable (Fin (Module.finrank K BK)) → ℂ
    | .unit i => (μ y)⁻¹ • l i (iota (c.symm y))
    | .unitInv i => l i (c.symm y)
    | .multiplier => ((μ y)⁻¹ : ℝ)
    | .multiplierInv => μ y
  have hμinv : ContDiffOn ℝ ∞ (fun y => (μ y)⁻¹) O := hμ.contDiffOn.inv fun _ hy => hy
  have hf i : ContDiffOn ℝ ∞ (fun y => f y i) O := by
    cases i with
    | unit i => exact hμinv.smul ((l i).comp (iota.comp c.symm.toLinearMap)).toContinuousLinearMap.contDiff.contDiffOn
    | unitInv i => exact ((l i).comp c.symm.toLinearMap).toContinuousLinearMap.contDiff.contDiffOn
    | multiplier => exact Complex.ofRealCLM.contDiff.comp_contDiffOn hμinv
    | multiplierInv => exact Complex.ofRealCLM.contDiff.comp_contDiffOn hμ.contDiffOn
  let ψ : G →* (σK).Points ℂ := (baseChangeTowerSimilitudes K ℂ σ).toMonoidHom.comp ((σ).pointsMap φ)
  have hfval (x : G) : f (c x.realElement) = (σK).similitudeValues b (ψ x⁻¹) := by
    funext i
    cases i with
    | unit i =>
      change (μ (c x.realElement))⁻¹ • l i (iota (c.symm (c x.realElement))) = l i (x⁻¹).realElement
      rw [hμx, c.symm_apply_apply, inverse_realElement, map_smul]
    | unitInv i =>
      have hx : (ψ x⁻¹)⁻¹ = ψ x := by rw [map_inv, inv_inv]
      change l i (c.symm (c x.realElement)) = coordinate b ((ψ x⁻¹)⁻¹).val.1.val i
      rw [c.symm_apply_apply, hx]
      rfl
    | multiplier =>
      change ((μ (c x.realElement))⁻¹ : ℝ) = (algebraMap ℝ ℂ (multiplier ((σ).baseChange ℝ) x⁻¹ : ℝ))
      rw [hμx, map_inv, Units.val_inv_eq_inv_val]
      rfl
    | multiplierInv =>
      have hx : (ψ x⁻¹)⁻¹ = ψ x := by rw [map_inv, inv_inv]
      change (μ (c x.realElement) : ℂ) = ((ψ x⁻¹)⁻¹).val.2.val
      rw [hx, hμx]
      rfl
  refine ⟨O, isOpen_ne_fun hμ.continuous continuous_const, fun x => ?_, fun w => ?_⟩
  · change μ (c x.realElement) ≠ 0
    rw [hμx]
    exact (multiplier ((σ).baseChange ℝ) x).ne_zero
  · obtain ⟨F, hF, h⟩ := exists_smoothSpecialization D b hf
      (ρ.act ((σK).similitudeCoordinateRing b) ((σK).universalSimilitude b)
        ((1 : (σK).similitudeCoordinateRing b) ⊗ₜ[K] w))
    refine ⟨F, hF, fun x => ?_⟩
    rw [h (ψ x⁻¹) _ (hfval x), ← AlgebraicRepresentation.act_one_tmul b ρ]
    rw [D.coefficientRepresentation_apply, ← baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints]
    rfl

/-- Origin evaluation with the coefficient action of the frame undone. -/
def cmHarrisFullUntwistedOrigin {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) (Y : Fin q → M) :
    ℂ ⊗[K] W :=
  ρℝ t⁻¹ ((e).symm (cmHarrisFullOriginValue D C U ρ s t g Y))

/-- Every coefficient of untwisted origin evaluation is smooth on the real similitude group. -/
theorem isSmoothReal_cmHarrisFullUntwistedOrigin {q : ℕ} (s : (Ω).X q) (g : Gf)
    (Y : Fin q → M) (i : CoefficientIndex K W) :
    (σ).IsSmoothReal (fun x =>
      e (cmHarrisFullUntwistedOrigin D C U ρ s (chart x) g Y) i) := by
  intro m c x₀
  obtain ⟨O, hO, hOmem, hOext⟩ := cmHarrisFullInverseCoefficient_local D C ρ c
  choose col hcol hcolval using fun j : CoefficientIndex K W => hOext (coefficientBasis K W j)
  obtain ⟨P, vext, hP, hPmem, hvext, hval⟩ := cmHarrisFullOriginValue_local D C U ρ s g Y c x₀
  refine ⟨O ∩ P, fun y => ∑ j, vext y j * col j y i,
    hO.inter hP, ⟨hOmem x₀, hPmem⟩, ?_, ?_⟩
  · apply ContDiffOn.sum
    intro j _
    exact ((contDiff_apply ℝ (fun _ : CoefficientIndex K W => ℂ) j).comp_contDiffOn
      (hvext.mono inter_subset_right)).mul
        ((contDiff_apply ℝ (fun _ : CoefficientIndex K W => ℂ) i).comp_contDiffOn
          ((hcol j).mono inter_subset_left))
  · intro x hx
    let b := Algebra.TensorProduct.basis ℂ (coefficientBasis K W)
    let v := (e).symm (cmHarrisFullOriginValue D C U ρ s (chart x) g Y)
    have hcoord : b.equivFun v = vext (c x.realElement) := by
      change e ((e).symm _) = _
      rw [LinearEquiv.apply_symm_apply, hval x hx.2]
    have hsum : ∑ j, vext (c x.realElement) j • b j = v := by
      rw [← hcoord, Module.Basis.sum_equivFun]
    have hchart : (chart x)⁻¹ = chart x⁻¹ := by
      let x' : ((σ).baseChange ℝ).similitudes := x
      exact (map_inv chart x').symm
    change e (ρℝ (chart x)⁻¹ v) i = ∑ j, vext (c x.realElement) j * col j (c x.realElement) i
    rw [hchart, ← coefficientRepresentation_cmHarrisRealPoint, cmHarrisRealPoint_chart,
      ← hsum, map_sum, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, show b j = _ from
      Algebra.TensorProduct.basis_apply (coefficientBasis K W) j, hcolval j x]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
