import Langlands.Shimura.Unitary.ClozelMultiplierNormOnPoints
import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Langlands.Shimura.Unitary.SimilitudeLieChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smoothness and differentiation of the multiplier norm twist -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "ν₀" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "χ" => D.clozelMultiplierNormOnPoints
local notation "φ" => D.complexLieChartEquiv C

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
/-- The multiplier of a real similitude is recovered from a quadratic function
of its real algebra coordinate. Taking the square root of its absolute value
is smooth where this multiplier is nonzero. -/
theorem isSmoothReal_clozelMultiplierNormOnPoints (e : ℕ) :
    (σ).IsSmoothReal (fun g => (χ e (g, 1) : ℂ)) := by
  have h1 : (1 : B) ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    apply D.injective_algebraMap_real
    simpa only [_root_.map_one, _root_.map_zero] using h
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ h1
  intro d b g₀
  let t (y : Fin d → ℝ) := ℓ (b.symm y * ((σ).baseChange ℝ) (b.symm y))
  let bil := ((LinearMap.mul ℝ B).compr₂ ℓ).compl₁₂ b.symm.toLinearMap
    (((σ).baseChange ℝ).linear.comp b.symm.toLinearMap)
  let T : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  have ht : ContDiff ℝ ∞ t := T.contDiff.clm_apply contDiff_id
  have hval (g : (σ).Points ℝ) :
      t (b g.realElement) = (((σ).baseChange ℝ).multiplier g : ℝ) := by
    have hg := (((σ).baseChange ℝ).mem_similitudes_iff g.val).mp g.property
    change g.realElement * ((σ).baseChange ℝ) g.realElement =
      algebraMap ℝ B (((σ).baseChange ℝ).multiplier g : ℝ) at hg
    change ℓ (b.symm (b g.realElement) * ((σ).baseChange ℝ) (b.symm (b g.realElement))) = _
    rw [b.symm_apply_apply, hg, Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  let U := {y | t y ≠ 0}
  let q (y : Fin d → ℝ) := Real.sqrt |t y|
  have hU : IsOpen U := isOpen_ne_fun ht.continuous continuous_const
  have hq : ContDiffOn ℝ ∞ q U :=
    (ht.contDiffOn.abs (fun _ hy => hy)).sqrt (fun _ hy => abs_ne_zero.mpr hy)
  refine ⟨U, fun y => (q y : ℂ) ^ e, hU, ?_,
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hq).pow e, fun g _ => ?_⟩
  · change t (b g₀.realElement) ≠ 0
    rw [hval]
    exact (((σ).baseChange ℝ).multiplier g₀).ne_zero
  · change (χ e (g, 1) : ℂ) = (q (b g.realElement) : ℂ) ^ e
    rw [D.clozelMultiplierNormOnPoints_real, show q (b g.realElement) =
        Real.sqrt |t (b g.realElement)| from rfl, hval]

set_option maxHeartbeats 850000 in
/-- Pointwise multiplication by the norm twist preserves smooth functions. -/
def clozelMultiplierTwistSmooth (e : ℕ) : D.smoothFunctions →ₗ[ℂ] D.smoothFunctions where
  toFun f := ⟨fun p => (χ e p : ℂ) * f.val p, by
    intro y d b g₀
    obtain ⟨U, H, hU, hgU, hH, hval⟩ := D.isSmoothReal_clozelMultiplierNormOnPoints e d b g₀
    obtain ⟨V, F, hV, hgV, hF, hf⟩ := f.property y d b g₀
    let c := (χ e (1, y) : ℂ)
    refine ⟨U ∩ V, fun x => (H x * c) * F x, hU.inter hV, ⟨hgU, hgV⟩, ?_, ?_⟩
    · exact ((hH.mono Set.inter_subset_left).mul contDiffOn_const).mul
        (hF.mono Set.inter_subset_right)
    · intro g hg
      have hsplit : χ e (g, y) = χ e (g, 1) * χ e (1, y) := by
        rw [← _root_.map_mul]
        simp only [Prod.mk_mul_mk, mul_one, one_mul]
      have hreal : (χ e (g, 1) : ℂ) = H (b g.realElement) := hval g hg.1
      have hform : f.val (g, y) = F (b g.realElement) := hf g hg.2
      change (χ e (g, y) : ℂ) * f.val (g, y) = _
      rw [hsplit, Units.val_mul, hreal, hform]⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    funext p
    exact mul_left_comm _ a _

set_option maxHeartbeats 850000 in
/-- The differential of `|ν|^(e/2)` is `e/2` times the multiplier coordinate. -/
def clozelMultiplierLieCharacter (e : ℕ) : D.complexLieAlgebra →ₗ[ℂ] ℂ where
  toFun X := ((e : ℂ) / 2) * (φ X).factor
  map_add' X Y := by
    rw [map_add]
    exact mul_add _ _ _
  map_smul' c X := by
    rw [map_smul]
    change (e : ℂ) / 2 * (c * (φ X).factor) = c * ((e : ℂ) / 2 * (φ X).factor)
    ring

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem clozelMultiplierLieCharacter_tmul (e : ℕ) (s : ℂ) (X : D.realLieAlgebra) :
    D.clozelMultiplierLieCharacter C e (s ⊗ₜ[ℝ] X) =
      s * (((e : ℝ) / 2 * ν₀ X : ℝ) : ℂ) := by
  change (e : ℂ) / 2 * (φ (s ⊗ₜ[ℝ] X)).factor = _
  rw [D.complexLieChartEquiv_tmul C]
  change (e : ℂ) / 2 * (s * (ν₀ X : ℂ)) = _
  push_cast
  ring

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem clozelMultiplierLieCharacter_lie (e : ℕ) (X Y : D.complexLieAlgebra) :
    D.clozelMultiplierLieCharacter C e ⁅X, Y⁆ = 0 := by
  change (e : ℂ) / 2 * (φ ⁅X, Y⁆).factor = 0
  rw [(φ).map_lie, HarrisLieAlgebra.lie_def]
  change (e : ℂ) / 2 * ((φ X).factor * (φ Y).factor - (φ Y).factor * (φ X).factor) = 0
  ring

set_option maxHeartbeats 950000 in
/-- Along the real exponential curve the norm twist differentiates to its
multiplier functional. -/
theorem hasDerivAt_clozelMultiplierNormOnPoints_exp (e : ℕ) (X : D.realLieAlgebra) :
    HasDerivAt (fun t : ℝ => (χ e (D.pointsExp C (t • X), 1) : ℂ))
      (D.clozelMultiplierLieCharacter C e ((1 : ℂ) ⊗ₜ[ℝ] X)) 0 := by
  let a := ν₀ X / 2
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  change HasDerivAt (fun t : ℝ => (Real.exp (t * a) : ℂ)) (a : ℂ) 0 at h
  have heq (t : ℝ) :
      (χ e (D.pointsExp C (t • X), 1) : ℂ) = (Real.exp (t * a) : ℂ) ^ e := by
    rw [D.clozelMultiplierNormOnPoints_real]
    change (Real.sqrt |Real.exp (ν₀ (t • X))| : ℂ) ^ e = _
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_half, map_smul, smul_eq_mul]
    rw [show t * ν₀ X / 2 = t * a by unfold a; ring]
  simp_rw [heq]
  rw [D.clozelMultiplierLieCharacter_tmul C, one_mul]
  convert h.pow e using 1
  simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_pow, mul_one, a]
  push_cast
  ring

set_option maxHeartbeats 1100000 in
private theorem smoothDerivative_clozelMultiplierTwistSmooth (e : ℕ)
    (X : D.realLieAlgebra) (f : D.smoothFunctions) :
    D.smoothDerivative C X (D.clozelMultiplierTwistSmooth e f) =
      D.clozelMultiplierTwistSmooth e (D.smoothDerivative C X f +
        D.clozelMultiplierLieCharacter C e ((1 : ℂ) ⊗ₜ[ℝ] X) • f) := by
  apply Subtype.ext
  funext p
  let c := D.clozelMultiplierLieCharacter C e ((1 : ℂ) ⊗ₜ[ℝ] X)
  let f₁ (t : ℝ) := f.val (p.1 * D.pointsExp C (t • X), p.2)
  let χ₁ (t : ℝ) := (χ e (D.pointsExp C (t • X), 1) : ℂ)
  let Y := D.rightDerivative C X (fun x => f.val (x, p.2)) p.1
  obtain ⟨Ω, F, hΩ, hg, hF, hloc⟩ := smoothFunctions_isSmoothIn f p.2 p.1
  have hd := hasDerivAt_of_localModel (C := C) hΩ hF hloc X hg
  have hf : HasDerivAt f₁ Y 0 := by
    change HasDerivAt f₁ _ 0 at hd
    rw [← D.rightDerivative_eq_of_localModel hΩ hF hloc X hg] at hd
    exact hd
  have hχ : HasDerivAt χ₁ c 0 := D.hasDerivAt_clozelMultiplierNormOnPoints_exp C e X
  have hx0 : D.pointsExp C ((0 : ℝ) • X) = 1 := by rw [zero_smul, D.pointsExp_zero]
  have hF0 : f₁ 0 = f.val p := by
    change f.val (p.1 * D.pointsExp C ((0 : ℝ) • X), p.2) = _
    rw [hx0, mul_one]
  have hχ0 : χ₁ 0 = 1 := by
    change (χ e (D.pointsExp C ((0 : ℝ) • X), 1) : ℂ) = _
    rw [hx0, show ((1, 1) : D.AdelicPoints) = 1 from rfl, _root_.map_one, Units.val_one]
  have hprod := (hχ.mul hf).const_mul (χ e p : ℂ)
  rw [hF0, hχ0, one_mul, add_comm] at hprod
  have hfun (t : ℝ) :
      (D.clozelMultiplierTwistSmooth e f).val (p.1 * D.pointsExp C (t • X), p.2) =
        (χ e p : ℂ) * (χ₁ t * f₁ t) := by
    change (χ e (p.1 * D.pointsExp C (t • X), p.2) : ℂ) * f₁ t = _
    have hp : (p.1 * D.pointsExp C (t • X), p.2) =
        p * (D.pointsExp C (t • X), 1) := by
      rw [Prod.mul_def, mul_one]
    rw [hp, _root_.map_mul, Units.val_mul, mul_assoc]
  change deriv (fun t : ℝ =>
    (D.clozelMultiplierTwistSmooth e f).val (p.1 * D.pointsExp C (t • X), p.2)) 0 =
      (χ e p : ℂ) * (Y + c * f.val p)
  simp_rw [hfun]
  exact hprod.deriv

set_option maxHeartbeats 1100000 in
/-- The product rule for the complexified Lie action after multiplication by
the norm twist. -/
theorem smoothLie_clozelMultiplierTwistSmooth (e : ℕ)
    (X : D.complexLieAlgebra) (f : D.smoothFunctions) :
    D.smoothLie C X (D.clozelMultiplierTwistSmooth e f) =
      D.clozelMultiplierTwistSmooth e (D.smoothLie C X f +
        D.clozelMultiplierLieCharacter C e X • f) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, add_smul]
    abel
  | tmul s X =>
    have hs : s ⊗ₜ[ℝ] X = s • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [hs, map_smul, LinearMap.smul_apply,
      D.smoothLie_tmul C, one_smul, D.smoothDerivative_clozelMultiplierTwistSmooth C]
    rw [← (D.clozelMultiplierTwistSmooth e).map_smul, smul_add, smul_smul, smul_eq_mul]

end Langlands.Shimura.CentralSimpleUnitaryData
