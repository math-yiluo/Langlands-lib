import Langlands.Shimura.Unitary.ClozelAutomorphicMultiplierTwist
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Analysis.ContinuousExponentialCharacter

/-! # The complex-power multiplier twist of automorphic forms

For central simple unitary data `D` and a complex number `s`, the character
`p ↦ |ν(p)|_𝔸^{s/2}` of `GG(𝔸) = GG(ℝ) × GG(𝔸_f)`, where `|ν(p)|_𝔸` is the idelic absolute value
of the similitude multiplier, is trivial on `GG(ℚ)` and on an open subgroup of `GG(𝔸_f)`, smooth
in the archimedean variable, and differentiates to `s/2` times the multiplier coordinate of the
Lie algebra. Multiplication by it therefore preserves automorphic forms
(`multiplierCpowTwistAutomorphicForms`), and it shifts the Lie action by that functional
(`smoothLie_multiplierCpowTwistSmooth`). This extends the integral powers
`clozelMultiplierTwistAutomorphicForms` of `Langlands.Shimura.Unitary.ClozelAutomorphicMultiplierTwist`
to complex exponents. On the positive real scalars the twist takes the value `r^s`, so it
identifies the forms of character `χ` with those of character `χ · r^s`
(`multiplierCpowCharacterTwist`). A character of the positive real scalars occurring on a
nonzero space of forms is a complex power (`exists_positiveRealCpow_of_ne_bot`).

See `MultiplierCpowTwist.md`.
-/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ContDiff TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Global Langlands.GroupScheme AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "ν" => character ℚ G D.rationalMultiplier
local notation "N₁" => D.clozelMultiplierNormOnPoints 1
local notation "ν₀" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "φ" => D.complexLieChartEquiv C
local notation "U" => D.EnvelopingAlgebra
local notation "j" => (UniversalEnvelopingAlgebra.ι ℂ : D.complexLieAlgebra →ₗ⁅ℂ⁆ U)

/-! ### The norm `√|ν(p)|_𝔸` and its complex powers -/

omit [IsScalarTower E F A] in
theorem exists_clozelMultiplierNormOnPoints_one_eq (p : D.AdelicPoints) :
    ∃ r : ℝ, 0 < r ∧ (N₁ p : ℂ) = r := by
  set r : ℝ≥0 := NNReal.sqrt (IdeleAbsoluteValue.full ℚ (ν (D.adelicPointsContinuousEquiv.symm p)))
    with hr
  refine ⟨(r : ℝ), ?_, ?_⟩
  · exact NNReal.coe_pos.mpr (NNReal.sqrt_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _)))
  change (D.clozelMultiplierNormTwist 1 (D.adelicPointsContinuousEquiv.symm p) : ℂ) = _
  rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply, pow_one]
  rfl

/-- The positive real `√|ν(p)|_𝔸`, the value of `clozelMultiplierNormOnPoints 1`. -/
def multiplierNorm (p : D.AdelicPoints) : ℝ := (N₁ p : ℂ).re

omit [IsScalarTower E F A] in
theorem multiplierNorm_pos (p : D.AdelicPoints) : 0 < D.multiplierNorm p := by
  obtain ⟨r, hr, h⟩ := D.exists_clozelMultiplierNormOnPoints_one_eq p
  rw [multiplierNorm, h, Complex.ofReal_re]
  exact hr

omit [IsScalarTower E F A] in
theorem ofReal_multiplierNorm (p : D.AdelicPoints) :
    ((D.multiplierNorm p : ℝ) : ℂ) = (N₁ p : ℂ) := by
  obtain ⟨r, -, h⟩ := D.exists_clozelMultiplierNormOnPoints_one_eq p
  rw [multiplierNorm, h, Complex.ofReal_re]

omit [IsScalarTower E F A] in
theorem multiplierNorm_mul (p q : D.AdelicPoints) :
    D.multiplierNorm (p * q) = D.multiplierNorm p * D.multiplierNorm q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_multiplierNorm, ofReal_multiplierNorm, ofReal_multiplierNorm,
    _root_.map_mul, Units.val_mul]

omit [IsScalarTower E F A] in
theorem multiplierNorm_one : D.multiplierNorm 1 = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_multiplierNorm, _root_.map_one, Units.val_one, Complex.ofReal_one]

omit [IsScalarTower E F A] in
theorem multiplierNorm_real (g : (σ).Points ℝ) :
    D.multiplierNorm (g, 1) = Real.sqrt |(((σ).baseChange ℝ).multiplier g : ℝˣ).val| := by
  apply Complex.ofReal_injective
  rw [ofReal_multiplierNorm, D.clozelMultiplierNormOnPoints_real, pow_one]

omit [IsScalarTower E F A] in
theorem exists_open_finite_multiplierNorm :
    ∃ L : OpenSubgroup (σ).FiniteAdelicPoints, ∀ h ∈ L, D.multiplierNorm (1, h) = 1 := by
  obtain ⟨L, hL⟩ := D.clozelMultiplierNormOnPoints_exists_open_finite 1
  refine ⟨L, fun h hh => Complex.ofReal_injective ?_⟩
  rw [ofReal_multiplierNorm, hL h hh, Units.val_one, Complex.ofReal_one]

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
theorem multiplierNorm_rationalDiagonal (g₀ : (σ).similitudes) :
    D.multiplierNorm (D.rationalDiagonal g₀) = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_multiplierNorm, Complex.ofReal_one]
  let a := D.rationalPointsEquiv.symm g₀
  have ha := D.adelicPointsContinuousEquiv_rational a
  rw [D.rationalPointsEquiv.apply_symm_apply g₀] at ha
  rw [← ha]
  change ((D.clozelMultiplierNormTwist 1 (D.adelicPointsContinuousEquiv.symm
    (D.adelicPointsContinuousEquiv (rational ℚ G a))) : ℂˣ) : ℂ) = 1
  rw [ContinuousMulEquiv.symm_apply_apply, D.clozelMultiplierNormTwist_rational, Units.val_one]

theorem ofReal_cpow_ne_zero {r : ℝ} (hr : 0 < r) (s : ℂ) : (r : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact Complex.exp_ne_zero _

/-- **The complex-power multiplier twist** `p ↦ |ν(p)|_𝔸^{s/2} = (√|ν(p)|_𝔸)^s`, a character of
`GG(ℝ) × GG(𝔸_f)` with values in `ℂˣ`. -/
def multiplierCpowOnPoints (s : ℂ) : D.AdelicPoints →* ℂˣ where
  toFun p := Units.mk0 ((D.multiplierNorm p : ℂ) ^ s)
    (ofReal_cpow_ne_zero (D.multiplierNorm_pos p) s)
  map_one' := Units.ext (by
    rw [Units.val_mk0, multiplierNorm_one, Complex.ofReal_one, Complex.one_cpow, Units.val_one])
  map_mul' p q := Units.ext (by
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, multiplierNorm_mul,
      Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (D.multiplierNorm_pos p).le
      (D.multiplierNorm_pos q).le s)

local notation "η" => D.multiplierCpowOnPoints

omit [IsScalarTower E F A] in
theorem multiplierCpowOnPoints_apply (s : ℂ) (p : D.AdelicPoints) :
    (η s p : ℂ) = (D.multiplierNorm p : ℂ) ^ s :=
  rfl

omit [IsScalarTower E F A] in
theorem multiplierCpowOnPoints_rationalDiagonal (s : ℂ) (g₀ : (σ).similitudes) :
    η s (D.rationalDiagonal g₀) = 1 :=
  Units.ext (by
    rw [multiplierCpowOnPoints_apply, multiplierNorm_rationalDiagonal, Complex.ofReal_one,
      Complex.one_cpow, Units.val_one])

omit [IsScalarTower E F A] in
theorem exists_open_finite_multiplierCpowOnPoints (s : ℂ) :
    ∃ L : OpenSubgroup (σ).FiniteAdelicPoints, ∀ h ∈ L, η s (1, h) = 1 := by
  obtain ⟨L, hL⟩ := D.exists_open_finite_multiplierNorm
  refine ⟨L, fun h hh => Units.ext ?_⟩
  rw [multiplierCpowOnPoints_apply, hL h hh, Complex.ofReal_one, Complex.one_cpow, Units.val_one]

omit [IsScalarTower E F A] in
/-- The real component: `|ν(g)|^{s/2} = exp (s · log √|ν(g)|)`. -/
theorem multiplierCpowOnPoints_real (s : ℂ) (g : (σ).Points ℝ) :
    (η s (g, 1) : ℂ) = Complex.exp
      ((Real.log (Real.sqrt |(((σ).baseChange ℝ).multiplier g : ℝˣ).val|) : ℂ) * s) := by
  rw [multiplierCpowOnPoints_apply, ← multiplierNorm_real,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (D.multiplierNorm_pos _).ne'),
    Complex.ofReal_log (D.multiplierNorm_pos _).le]

/-! ### Smoothness and the differential -/

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
/-- The real component of the twist is smooth: it is `exp (s · log √|t|)` for a quadratic
function `t` of the real algebra coordinate recovering the multiplier. -/
theorem isSmoothReal_multiplierCpowOnPoints (s : ℂ) :
    (σ).IsSmoothReal (fun g => (η s (g, 1) : ℂ)) := by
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
  let V := {y | t y ≠ 0}
  let q (y : Fin d → ℝ) := Real.sqrt |t y|
  have hV : IsOpen V := isOpen_ne_fun ht.continuous continuous_const
  have hq : ContDiffOn ℝ ∞ q V :=
    (ht.contDiffOn.abs (fun _ hy => hy)).sqrt (fun _ hy => abs_ne_zero.mpr hy)
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (q y)) V :=
    hq.log fun y hy => (Real.sqrt_pos.mpr (abs_pos.mpr hy)).ne'
  refine ⟨V, fun y => Complex.exp ((Real.log (q y) : ℂ) * s), hV, ?_,
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const).cexp,
    fun g _ => ?_⟩
  · change t (b g₀.realElement) ≠ 0
    rw [hval]
    exact (((σ).baseChange ℝ).multiplier g₀).ne_zero
  · change (η s (g, 1) : ℂ) = Complex.exp ((Real.log (q (b g.realElement)) : ℂ) * s)
    rw [D.multiplierCpowOnPoints_real, show q (b g.realElement) =
        Real.sqrt |t (b g.realElement)| from rfl, hval]

set_option maxHeartbeats 850000 in
/-- Pointwise multiplication by the twist `|ν|_𝔸^{s/2}` preserves smooth functions. -/
def multiplierCpowTwistSmooth (s : ℂ) : D.smoothFunctions →ₗ[ℂ] D.smoothFunctions where
  toFun f := ⟨fun p => (η s p : ℂ) * f.val p, by
    intro y d b g₀
    obtain ⟨V, H, hV, hgV, hH, hval⟩ := D.isSmoothReal_multiplierCpowOnPoints s d b g₀
    obtain ⟨W, F, hW, hgW, hF, hf⟩ := f.property y d b g₀
    let c := (η s (1, y) : ℂ)
    refine ⟨V ∩ W, fun x => (H x * c) * F x, hV.inter hW, ⟨hgV, hgW⟩, ?_, ?_⟩
    · exact ((hH.mono Set.inter_subset_left).mul contDiffOn_const).mul
        (hF.mono Set.inter_subset_right)
    · intro g hg
      have hsplit : η s (g, y) = η s (g, 1) * η s (1, y) := by
        rw [← _root_.map_mul]
        simp only [Prod.mk_mul_mk, mul_one, one_mul]
      have hreal : (η s (g, 1) : ℂ) = H (b g.realElement) := hval g hg.1
      have hform : f.val (g, y) = F (b g.realElement) := hf g hg.2
      change (η s (g, y) : ℂ) * f.val (g, y) = _
      rw [hsplit, Units.val_mul, hreal, hform]⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    funext p
    exact mul_left_comm _ a _

local notation "T" => D.multiplierCpowTwistSmooth

set_option maxHeartbeats 850000 in
/-- The differential of `|ν|^{s/2}`: `s/2` times the multiplier coordinate. -/
def multiplierCpowLieCharacter (s : ℂ) : D.complexLieAlgebra →ₗ[ℂ] ℂ where
  toFun X := (s / 2) * (φ X).factor
  map_add' X Y := by
    rw [map_add]
    exact mul_add _ _ _
  map_smul' c X := by
    rw [map_smul]
    change s / 2 * (c * (φ X).factor) = c * (s / 2 * (φ X).factor)
    ring

local notation "λₛ" => D.multiplierCpowLieCharacter C

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem multiplierCpowLieCharacter_tmul (s c : ℂ) (X : D.realLieAlgebra) :
    λₛ s (c ⊗ₜ[ℝ] X) = c * (s / 2 * (ν₀ X : ℂ)) := by
  change s / 2 * (φ (c ⊗ₜ[ℝ] X)).factor = _
  rw [D.complexLieChartEquiv_tmul C]
  change s / 2 * (c * (ν₀ X : ℂ)) = _
  ring

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
theorem multiplierCpowLieCharacter_lie (s : ℂ) (X Y : D.complexLieAlgebra) :
    λₛ s ⁅X, Y⁆ = 0 := by
  change s / 2 * (φ ⁅X, Y⁆).factor = 0
  rw [(φ).map_lie, HarrisLieAlgebra.lie_def]
  change s / 2 * ((φ X).factor * (φ Y).factor - (φ Y).factor * (φ X).factor) = 0
  ring

set_option maxHeartbeats 950000 in
/-- Along the real exponential curve the twist differentiates to its multiplier functional. -/
theorem hasDerivAt_multiplierCpowOnPoints_exp (s : ℂ) (X : D.realLieAlgebra) :
    HasDerivAt (fun t : ℝ => (η s (D.pointsExp C (t • X), 1) : ℂ))
      (λₛ s ((1 : ℂ) ⊗ₜ[ℝ] X)) 0 := by
  let a := ν₀ X / 2
  have heq (t : ℝ) :
      (η s (D.pointsExp C (t • X), 1) : ℂ) = Complex.exp (((t * a : ℝ) : ℂ) * s) := by
    rw [D.multiplierCpowOnPoints_real]
    change Complex.exp ((Real.log (Real.sqrt |Real.exp (ν₀ (t • X))|) : ℂ) * s) = _
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_half, Real.log_exp, map_smul, smul_eq_mul]
    rw [show t * ν₀ X / 2 = t * a by unfold a; ring]
  simp_rw [heq]
  rw [D.multiplierCpowLieCharacter_tmul C, one_mul]
  have hd : HasDerivAt (fun t : ℝ => ((t * a : ℝ) : ℂ) * s) ((a : ℂ) * s) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (a : ℂ)).mul_const s
    convert h using 1
    · funext t
      push_cast
      rfl
    · simp
  convert hd.cexp using 1
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, a]
  push_cast
  ring

set_option maxHeartbeats 1100000 in
private theorem smoothDerivative_multiplierCpowTwistSmooth (s : ℂ)
    (X : D.realLieAlgebra) (f : D.smoothFunctions) :
    D.smoothDerivative C X (T s f) =
      T s (D.smoothDerivative C X f + λₛ s ((1 : ℂ) ⊗ₜ[ℝ] X) • f) := by
  apply Subtype.ext
  funext p
  let c := λₛ s ((1 : ℂ) ⊗ₜ[ℝ] X)
  let f₁ (t : ℝ) := f.val (p.1 * D.pointsExp C (t • X), p.2)
  let χ₁ (t : ℝ) := (η s (D.pointsExp C (t • X), 1) : ℂ)
  let Y := D.rightDerivative C X (fun x => f.val (x, p.2)) p.1
  obtain ⟨Ω, F, hΩ, hg, hF, hloc⟩ := smoothFunctions_isSmoothIn f p.2 p.1
  have hd := hasDerivAt_of_localModel (C := C) hΩ hF hloc X hg
  have hf : HasDerivAt f₁ Y 0 := by
    change HasDerivAt f₁ _ 0 at hd
    rw [← D.rightDerivative_eq_of_localModel hΩ hF hloc X hg] at hd
    exact hd
  have hχ : HasDerivAt χ₁ c 0 := D.hasDerivAt_multiplierCpowOnPoints_exp C s X
  have hx0 : D.pointsExp C ((0 : ℝ) • X) = 1 := by rw [zero_smul, D.pointsExp_zero]
  have hF0 : f₁ 0 = f.val p := by
    change f.val (p.1 * D.pointsExp C ((0 : ℝ) • X), p.2) = _
    rw [hx0, mul_one]
  have hχ0 : χ₁ 0 = 1 := by
    change (η s (D.pointsExp C ((0 : ℝ) • X), 1) : ℂ) = _
    rw [hx0, show ((1, 1) : D.AdelicPoints) = 1 from rfl, _root_.map_one, Units.val_one]
  have hprod := (hχ.mul hf).const_mul (η s p : ℂ)
  rw [hF0, hχ0, one_mul, add_comm] at hprod
  have hfun (t : ℝ) :
      (T s f).val (p.1 * D.pointsExp C (t • X), p.2) = (η s p : ℂ) * (χ₁ t * f₁ t) := by
    change (η s (p.1 * D.pointsExp C (t • X), p.2) : ℂ) * f₁ t = _
    have hp : (p.1 * D.pointsExp C (t • X), p.2) = p * (D.pointsExp C (t • X), 1) := by
      rw [Prod.mul_def, mul_one]
    rw [hp, _root_.map_mul, Units.val_mul, mul_assoc]
  change deriv (fun t : ℝ => (T s f).val (p.1 * D.pointsExp C (t • X), p.2)) 0 =
      (η s p : ℂ) * (Y + c * f.val p)
  simp_rw [hfun]
  exact hprod.deriv

set_option maxHeartbeats 1100000 in
/-- **The product rule**: the Lie action on a twisted smooth function is the twist of the Lie
action shifted by the differential of the twist. -/
theorem smoothLie_multiplierCpowTwistSmooth (s : ℂ) (X : D.complexLieAlgebra)
    (f : D.smoothFunctions) :
    D.smoothLie C X (T s f) = T s (D.smoothLie C X f + λₛ s X • f) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, add_smul]
    abel
  | tmul c X =>
    have hs : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [hs, map_smul, LinearMap.smul_apply,
      D.smoothLie_tmul C, one_smul, D.smoothDerivative_multiplierCpowTwistSmooth C]
    rw [← (T s).map_smul, smul_add, smul_smul, smul_eq_mul]

/-! ### The enveloping algebra and automorphic forms -/

set_option maxHeartbeats 850000 in
private def cpowShiftEnvelopingLie (s c : ℂ) : D.complexLieAlgebra →ₗ⁅ℂ⁆ U where
  toLinearMap := (j).toLinearMap + (Algebra.linearMap ℂ U).comp (c • λₛ s)
  map_lie' {X Y} := by
    change (j) ⁅X, Y⁆ + algebraMap ℂ U (c * λₛ s ⁅X, Y⁆) =
      ⁅(j) X + algebraMap ℂ U (c * λₛ s X), (j) Y + algebraMap ℂ U (c * λₛ s Y)⁆
    rw [D.multiplierCpowLieCharacter_lie C, mul_zero, _root_.map_zero, add_zero, (j).map_lie]
    have hleft (a : ℂ) (u : U) : ⁅algebraMap ℂ U a, u⁆ = 0 := by
      change algebraMap ℂ U a * u - u * algebraMap ℂ U a = 0
      rw [Algebra.commutes, sub_self]
    have hright (a : ℂ) (u : U) : ⁅u, algebraMap ℂ U a⁆ = 0 := by
      change u * algebraMap ℂ U a - algebraMap ℂ U a * u = 0
      rw [Algebra.commutes, sub_self]
    simp only [add_lie, lie_add, hleft, hright, add_zero]

private def cpowShiftEnvelopingHom (s c : ℂ) : U →ₐ[ℂ] U :=
  UniversalEnvelopingAlgebra.lift ℂ (D.cpowShiftEnvelopingLie C s c)

omit [IsScalarTower ℚ F A] in
private theorem cpowShiftEnvelopingHom_ι (s c : ℂ) (X : D.complexLieAlgebra) :
    D.cpowShiftEnvelopingHom C s c ((j) X) = (j) X + algebraMap ℂ U (c * λₛ s X) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (D.cpowShiftEnvelopingLie C s c) X

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
private theorem cpowShiftEnvelopingHom_comp_neg (s c : ℂ) :
    (D.cpowShiftEnvelopingHom C s c).comp (D.cpowShiftEnvelopingHom C s (-c)) =
      AlgHom.id ℂ U := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext X
  change D.cpowShiftEnvelopingHom C s c (D.cpowShiftEnvelopingHom C s (-c) ((j) X)) = (j) X
  rw [D.cpowShiftEnvelopingHom_ι, map_add, D.cpowShiftEnvelopingHom_ι, AlgHom.commutes,
    add_assoc, ← map_add, neg_mul, add_neg_cancel, map_zero, add_zero]

/-- The automorphism of the enveloping algebra shifting each Lie generator `X` by
`multiplierCpowLieCharacter C s X`. -/
def multiplierCpowEnvelopingShift (s : ℂ) : U ≃ₐ[ℂ] U :=
  AlgEquiv.ofAlgHom (D.cpowShiftEnvelopingHom C s 1) (D.cpowShiftEnvelopingHom C s (-1))
    (D.cpowShiftEnvelopingHom_comp_neg C s 1)
    (by simpa only [neg_neg] using D.cpowShiftEnvelopingHom_comp_neg C s (-1))

omit [IsScalarTower ℚ F A] in
theorem multiplierCpowEnvelopingShift_ι (s : ℂ) (X : D.complexLieAlgebra) :
    D.multiplierCpowEnvelopingShift C s ((j) X) = (j) X + algebraMap ℂ U (λₛ s X) := by
  change D.cpowShiftEnvelopingHom C s 1 ((j) X) = _
  rw [D.cpowShiftEnvelopingHom_ι, one_mul]

set_option maxHeartbeats 1200000 in
/-- The product rule extended to the whole enveloping algebra. -/
theorem envelopingAction_multiplierCpowTwistSmooth (s : ℂ) (u : U) (f : D.smoothFunctions) :
    D.envelopingAction C u (T s f) =
      T s (D.envelopingAction C (D.multiplierCpowEnvelopingShift C s u) f) := by
  let a := D.multiplierCpowEnvelopingShift C s
  let ρ := D.envelopingAction C
  let S : Subalgebra ℂ U :=
    { carrier := {u | ∀ w : D.smoothFunctions, ρ u (T s w) = T s (ρ (a u) w)}
      mul_mem' := by
        intro x y hx hy w
        change ρ (x * y) (T s w) = T s (ρ (a (x * y)) w)
        simp only [_root_.map_mul, Module.End.mul_apply]
        rw [hy, hx]
      add_mem' := by
        intro x y hx hy w
        change ρ (x + y) (T s w) = T s (ρ (a (x + y)) w)
        simp only [map_add, LinearMap.add_apply]
        rw [hx, hy]
      algebraMap_mem' := by
        intro c w
        change ρ (algebraMap ℂ U c) (T s w) = T s (ρ (a (algebraMap ℂ U c)) w)
        rw [a.commutes, ρ.commutes]
        change c • T s w = T s (c • w)
        exact ((T s).map_smul c w).symm }
  have hS : Algebra.adjoin ℂ (Set.range (j)) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨X, rfl⟩ f
    rw [D.multiplierCpowEnvelopingShift_ι C, map_add, ρ.commutes, D.envelopingAction_ι,
      LinearMap.add_apply]
    exact D.smoothLie_multiplierCpowTwistSmooth C s X f
  rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range] at hS
  have hu : u ∈ (⊤ : Subalgebra ℂ U) := by trivial
  exact hS hu f

set_option maxHeartbeats 850000 in
private theorem isCenterFinite_multiplierCpowTwistSmooth (s : ℂ) {f : D.smoothFunctions}
    (hf : D.IsCenterFinite C f) : D.IsCenterFinite C (T s f) := by
  let a := D.multiplierCpowEnvelopingShift C s
  let ρ := (D.centerAction C).toMonoidHom
  let W := (orbitSpan ρ f).map (T s)
  have : Module.Finite ℂ (orbitSpan ρ f) := hf
  change Module.Finite ℂ (orbitSpan ρ (T s f))
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  let z' : D.EnvelopingCenter := ⟨a z.val, Subalgebra.mem_center_iff.mpr (by
    intro u
    obtain ⟨v, rfl⟩ := a.surjective u
    rw [← _root_.map_mul, ← _root_.map_mul, Subalgebra.mem_center_iff.mp z.property v])⟩
  change D.envelopingAction C z.val (T s f) ∈ W
  rw [D.envelopingAction_multiplierCpowTwistSmooth C]
  exact Submodule.mem_map_of_mem (action_mem_orbitSpan ρ z' f)

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
/-- Right translation of a twisted smooth function contributes the value of the twist at the
translating element. -/
theorem smoothTranslation_multiplierCpowTwistSmooth (s : ℂ) (p : D.AdelicPoints)
    (f : D.smoothFunctions) :
    D.smoothTranslation p (T s f) = T s ((η s p : ℂ) • D.smoothTranslation p f) := by
  apply Subtype.ext
  funext q
  change (η s (q * p) : ℂ) * f.val (q * p) = (η s q : ℂ) * ((η s p : ℂ) * f.val (q * p))
  rw [_root_.map_mul, Units.val_mul, mul_assoc]

set_option maxHeartbeats 1600000 in
private theorem multiplierCpowTwistSmooth_mem_automorphic (s : ℂ)
    {f : D.smoothFunctions} (hf : f ∈ D.smoothAutomorphicForms C) :
    T s f ∈ D.smoothAutomorphicForms C := by
  obtain ⟨hQ, ⟨K, hK⟩, hKfin, hZ⟩ := (D.mem_smoothAutomorphicForms_iff C f).mp hf
  refine (D.mem_smoothAutomorphicForms_iff C (T s f)).mpr ⟨?_, ?_, ?_,
    D.isCenterFinite_multiplierCpowTwistSmooth C s hZ⟩
  · intro g₀ p
    change (η s (D.rationalDiagonal g₀ * p) : ℂ) * f.val (D.rationalDiagonal g₀ * p) =
      (η s p : ℂ) * f.val p
    rw [_root_.map_mul, D.multiplierCpowOnPoints_rationalDiagonal, one_mul, hQ g₀ p]
  · obtain ⟨L, hL⟩ := D.exists_open_finite_multiplierCpowOnPoints s
    have := D.finite_rat
    refine ⟨⟨K.openSubgroup ⊓ L, K.isCompact.inter_right L.isClosed⟩, fun h hh p => ?_⟩
    have hp : (p.1, p.2 * h) = p * (1, h) := by rw [Prod.mul_def, mul_one]
    have hf' : f.val (p.1, p.2 * h) = f.val p := hK h hh.1 p
    change (η s (p.1, p.2 * h) : ℂ) * f.val (p.1, p.2 * h) = (η s p : ℂ) * f.val p
    rw [hf', hp, _root_.map_mul, hL h hh.2, mul_one]
  · let ρ := D.archimedeanTranslation C
    let W := (orbitSpan ρ f).map (T s)
    have : Module.Finite ℂ (orbitSpan ρ f) := hKfin
    change Module.Finite ℂ (orbitSpan ρ (T s f))
    apply Submodule.finiteDimensional_of_le (S₂ := W)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change D.smoothTranslation (k.val, 1) (T s f) ∈ W
    rw [D.smoothTranslation_multiplierCpowTwistSmooth]
    exact Submodule.mem_map_of_mem
      ((orbitSpan ρ f).smul_mem _ (action_mem_orbitSpan ρ k f))

set_option maxHeartbeats 850000 in
/-- **The twist preserves automorphic forms**: `f ↦ |ν|_𝔸^{s/2} · f`. -/
def multiplierCpowTwistAutomorphicForms (s : ℂ) :
    D.automorphicForms C →ₗ[ℂ] D.automorphicForms C :=
  (D.smoothFunctions.subtype ∘ₗ T s ∘ₗ D.automorphicToSmooth C).codRestrict
    (D.automorphicForms C) fun f =>
      (D.mem_automorphicForms_iff_smooth C _).mpr ⟨(T s (D.automorphicToSmooth C f)).property,
        D.multiplierCpowTwistSmooth_mem_automorphic C s (D.automorphicToSmooth_mem C f)⟩

theorem multiplierCpowTwistAutomorphicForms_apply (s : ℂ) (f : D.automorphicForms C)
    (p : D.AdelicPoints) :
    (D.multiplierCpowTwistAutomorphicForms C s f : D.AdelicPoints → ℂ) p =
      (η s p : ℂ) * (f : D.AdelicPoints → ℂ) p :=
  rfl


/-! ### Compatibility with the actions, and composition of twists -/

local notation "Tₐ" => D.multiplierCpowTwistAutomorphicForms C

theorem automorphicToSmooth_multiplierCpowTwistAutomorphicForms (s : ℂ)
    (f : D.automorphicForms C) :
    D.automorphicToSmooth C (Tₐ s f) = T s (D.automorphicToSmooth C f) :=
  rfl

omit [IsScalarTower E F A] in
theorem multiplierCpowOnPoints_add (s t : ℂ) (p : D.AdelicPoints) :
    η (s + t) p = η s p * η t p :=
  Units.ext (by
    rw [Units.val_mul, multiplierCpowOnPoints_apply, multiplierCpowOnPoints_apply,
      multiplierCpowOnPoints_apply,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (D.multiplierNorm_pos p).ne')])

omit [IsScalarTower E F A] in
theorem multiplierCpowOnPoints_zero (p : D.AdelicPoints) : η 0 p = 1 :=
  Units.ext (by rw [multiplierCpowOnPoints_apply, Complex.cpow_zero, Units.val_one])

theorem multiplierCpowTwistAutomorphicForms_add (s t : ℂ) (f : D.automorphicForms C) :
    Tₐ s (Tₐ t f) = Tₐ (s + t) f := by
  apply Subtype.ext
  funext p
  rw [multiplierCpowTwistAutomorphicForms_apply, multiplierCpowTwistAutomorphicForms_apply,
    multiplierCpowTwistAutomorphicForms_apply, multiplierCpowOnPoints_add, Units.val_mul,
    mul_assoc]

theorem multiplierCpowTwistAutomorphicForms_zero (f : D.automorphicForms C) : Tₐ 0 f = f := by
  apply Subtype.ext
  funext p
  rw [multiplierCpowTwistAutomorphicForms_apply, multiplierCpowOnPoints_zero, Units.val_one,
    one_mul]

set_option maxHeartbeats 850000 in
/-- Right translation by `k ∈ K_∞` of a twisted form contributes the value `|ν(k)|^{s/2}`. -/
theorem multiplierCpowTwistAutomorphicForms_kAction (s : ℂ) (k : D.archimedeanCentralizer C)
    (f : D.automorphicForms C) :
    D.automorphicKAction C k (Tₐ s f) =
      (η s ((k : (σ).Points ℝ), 1) : ℂ) • Tₐ s (D.automorphicKAction C k f) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicKAction,
    automorphicToSmooth_multiplierCpowTwistAutomorphicForms, map_smul,
    automorphicToSmooth_multiplierCpowTwistAutomorphicForms,
    automorphicToSmooth_automorphicKAction]
  have h := D.smoothTranslation_multiplierCpowTwistSmooth s ((k : (σ).Points ℝ), 1)
    (D.automorphicToSmooth C f)
  rw [(T s).map_smul] at h
  exact h

set_option maxHeartbeats 850000 in
/-- Right translation by `h ∈ GG(𝔸_f)` of a twisted form contributes the value
`|ν(h)|_f^{s/2}`. -/
theorem multiplierCpowTwistAutomorphicForms_finiteAction (s : ℂ) (h : (σ).FiniteAdelicPoints)
    (f : D.automorphicForms C) :
    D.automorphicFiniteAction C h (Tₐ s f) =
      (η s (1, h) : ℂ) • Tₐ s (D.automorphicFiniteAction C h f) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicFiniteAction,
    automorphicToSmooth_multiplierCpowTwistAutomorphicForms, map_smul,
    automorphicToSmooth_multiplierCpowTwistAutomorphicForms,
    automorphicToSmooth_automorphicFiniteAction]
  have h' := D.smoothTranslation_multiplierCpowTwistSmooth s (1, h) (D.automorphicToSmooth C f)
  rw [(T s).map_smul] at h'
  exact h'

set_option maxHeartbeats 850000 in
/-- The Lie algebra action on a twisted form is the twist of the action shifted by
`s/2` times the multiplier coordinate. -/
theorem multiplierCpowTwistAutomorphicForms_lie (s : ℂ) (X : D.complexLieAlgebra)
    (f : D.automorphicForms C) :
    D.automorphicLie C X (Tₐ s f) = Tₐ s (D.automorphicLie C X f + λₛ s X • f) := by
  apply D.automorphicToSmooth_injective C
  rw [automorphicToSmooth_automorphicLie, automorphicToSmooth_multiplierCpowTwistAutomorphicForms,
    automorphicToSmooth_multiplierCpowTwistAutomorphicForms, map_add, map_smul,
    automorphicToSmooth_automorphicLie]
  exact D.smoothLie_multiplierCpowTwistSmooth C s X _

/-! ### Twisting the character of the positive real scalars -/

/-- The character `r ↦ r^s` of the positive real scalars. -/
def positiveRealCpow (s : ℂ) : KottwitzReal.positiveRealScalars →* ℂˣ where
  toFun r := Units.mk0 ((((r : ℝˣ) : ℝ) : ℂ) ^ s) (ofReal_cpow_ne_zero r.property s)
  map_one' := Units.ext (by
    rw [Units.val_mk0, OneMemClass.coe_one, Units.val_one, Complex.ofReal_one, Complex.one_cpow,
      Units.val_one])
  map_mul' r t := Units.ext (by
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, Subgroup.coe_mul,
      Units.val_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (le_of_lt r.property) (le_of_lt t.property) s)

theorem positiveRealCpow_apply (s : ℂ) (r : KottwitzReal.positiveRealScalars) :
    (positiveRealCpow s r : ℂ) = (((r : ℝˣ) : ℝ) : ℂ) ^ s :=
  rfl

theorem positiveRealCpow_neg_mul (s : ℂ) (r : KottwitzReal.positiveRealScalars) :
    positiveRealCpow (-s) r * positiveRealCpow s r = 1 :=
  Units.ext (by
    rw [Units.val_mul, positiveRealCpow_apply, positiveRealCpow_apply, Complex.cpow_neg,
      inv_mul_cancel₀ (ofReal_cpow_ne_zero r.property s), Units.val_one])

local notation "z₊" => D.positiveRealScalarStabilizer C

/-- On a positive real scalar `r`, the twist takes the value `r^s`, since `ν(r) = r²`. -/
theorem multiplierCpowOnPoints_positiveRealScalarStabilizer (s : ℂ)
    (r : KottwitzReal.positiveRealScalars) :
    η s (((z₊ r : D.archimedeanCentralizer C) : (σ).Points ℝ), 1) = positiveRealCpow s r := by
  apply Units.ext
  have hr : Real.sqrt |((((σ).baseChange ℝ).multiplier
      ((z₊ r : D.archimedeanCentralizer C) : (σ).Points ℝ) : ℝˣ) : ℝ)| = ((r : ℝˣ) : ℝ) := by
    change Real.sqrt |((KottwitzReal.multiplier σ (KottwitzReal.scalarPoint σ (r : ℝˣ)) : ℝˣ) :
      ℝ)| = _
    rw [KottwitzReal.multiplier_scalarPoint, Units.val_pow_eq_pow_val,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (le_of_lt r.property)]
  rw [multiplierCpowOnPoints_apply, positiveRealCpow_apply, multiplierNorm_real, hr]

set_option maxHeartbeats 850000 in
/-- If `χ' = χ · (r ↦ r^s)`, the twist by `|ν|_𝔸^{s/2}` maps `𝒜_χ` into `𝒜_χ'`. -/
theorem multiplierCpowTwistAutomorphicForms_mem_characterForms (s : ℂ)
    {χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) {f : D.automorphicForms C}
    (hf : f ∈ D.automorphicCharacterForms C z₊ χ) :
    Tₐ s f ∈ D.automorphicCharacterForms C z₊ χ' := by
  rw [mem_characterVectors] at hf ⊢
  intro r
  have hr : D.automorphicKAction C (z₊ r) f = (χ r : ℂ) • f := hf r
  change D.automorphicKAction C (z₊ r) (Tₐ s f) = (χ' r : ℂ) • Tₐ s f
  rw [multiplierCpowTwistAutomorphicForms_kAction, hr, map_smul, smul_smul,
    multiplierCpowOnPoints_positiveRealScalarStabilizer, hχ, Units.val_mul, mul_comm]

/-- **The twist between character spaces**: if `χ' = χ · (r ↦ r^s)` on the positive real
scalars, multiplication by `|ν|_𝔸^{s/2}` is a linear isomorphism `𝒜_χ ≃ 𝒜_χ'`, with inverse
multiplication by `|ν|_𝔸^{-s/2}`. -/
def multiplierCpowCharacterTwist (s : ℂ) (χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ)
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) :
    D.automorphicCharacterForms C z₊ χ ≃ₗ[ℂ] D.automorphicCharacterForms C z₊ χ' where
  toFun f := ⟨Tₐ s f, D.multiplierCpowTwistAutomorphicForms_mem_characterForms C s hχ f.2⟩
  invFun g := ⟨Tₐ (-s) g, D.multiplierCpowTwistAutomorphicForms_mem_characterForms C (-s)
    (fun r => by
      rw [hχ, mul_assoc, mul_comm (positiveRealCpow s r), positiveRealCpow_neg_mul, mul_one])
    g.2⟩
  map_add' f g := Subtype.ext (map_add (Tₐ s) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (Tₐ s) c f.1)
  left_inv f := Subtype.ext (by
    change Tₐ (-s) (Tₐ s f.1) = f.1
    rw [multiplierCpowTwistAutomorphicForms_add, neg_add_cancel,
      multiplierCpowTwistAutomorphicForms_zero])
  right_inv g := Subtype.ext (by
    change Tₐ s (Tₐ (-s) g.1) = g.1
    rw [multiplierCpowTwistAutomorphicForms_add, add_neg_cancel,
      multiplierCpowTwistAutomorphicForms_zero])

local notation "Θ" => D.multiplierCpowCharacterTwist C

theorem coe_multiplierCpowCharacterTwist (s : ℂ) {χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) (f : D.automorphicCharacterForms C z₊ χ) :
    ((Θ s χ χ' hχ f : D.automorphicCharacterForms C z₊ χ') : D.automorphicForms C) = Tₐ s f :=
  rfl

theorem multiplierCpowCharacterTwist_kAction (s : ℂ)
    {χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) (k : D.archimedeanCentralizer C)
    (f : D.automorphicCharacterForms C z₊ χ) :
    D.automorphicCharacterKAction C z₊ χ' (D.positiveRealScalarStabilizer_commute C) k
        (Θ s χ χ' hχ f) =
      (η s ((k : (σ).Points ℝ), 1) : ℂ) •
        Θ s χ χ' hχ (D.automorphicCharacterKAction C z₊ χ
          (D.positiveRealScalarStabilizer_commute C) k f) :=
  Subtype.ext (D.multiplierCpowTwistAutomorphicForms_kAction C s k f.1)

theorem multiplierCpowCharacterTwist_lie (s : ℂ)
    {χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) (X : D.complexLieAlgebra)
    (f : D.automorphicCharacterForms C z₊ χ) :
    D.automorphicCharacterLieAction C z₊ χ' (D.positiveRealScalarStabilizer_ad C) X
        (Θ s χ χ' hχ f) =
      Θ s χ χ' hχ (D.automorphicCharacterLieAction C z₊ χ
          (D.positiveRealScalarStabilizer_ad C) X f + λₛ s X • f) :=
  Subtype.ext (D.multiplierCpowTwistAutomorphicForms_lie C s X f.1)

theorem multiplierCpowCharacterTwist_finiteAction (s : ℂ)
    {χ χ' : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hχ : ∀ r, χ' r = χ r * positiveRealCpow s r) (h : (σ).FiniteAdelicPoints)
    (f : D.automorphicCharacterForms C z₊ χ) :
    D.automorphicCharacterFiniteAction C z₊ χ' h (Θ s χ χ' hχ f) =
      (η s (1, h) : ℂ) • Θ s χ χ' hχ (D.automorphicCharacterFiniteAction C z₊ χ h f) :=
  Subtype.ext (D.multiplierCpowTwistAutomorphicForms_finiteAction C s h f.1)


/-! ### The character on a nonzero space is a complex power -/

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The real algebra coordinate of `g · r`, for a real scalar `r`, is `r` times that of `g`. -/
theorem realElement_mul_scalarPoint (g : (σ).Points ℝ) (r : ℝˣ) :
    (g * KottwitzReal.scalarPoint σ r).realElement = (r : ℝ) • g.realElement := by
  rw [Points.realElement_mul, Algebra.smul_def, Algebra.commutes]
  rfl

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 1600000 in
/-- **The character on a nonzero space is a complex power**: if `𝒜_χ₀ ≠ 0`, then
`χ₀ (r) = r^s` for some complex number `s`. Along the positive real scalars a nonzero form is
a nonzero multiple of `χ₀`; since the form is smooth, `χ₀` is continuous, hence a complex
power. -/
theorem exists_positiveRealCpow_of_ne_bot {χ₀ : KottwitzReal.positiveRealScalars →* ℂˣ}
    (hne : D.automorphicCharacterForms C z₊ χ₀ ≠ ⊥) :
    ∃ s : ℂ, ∀ r, χ₀ r = positiveRealCpow s r := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, hp⟩ : ∃ p, (f : D.AdelicPoints → ℂ) p ≠ 0 := by
    by_contra hcon
    exact hf0 (Subtype.ext (funext fun p => not_not.mp fun h => hcon ⟨p, h⟩))
  let pos : ∀ r : ℝ, 0 < r → KottwitzReal.positiveRealScalars :=
    fun r h => ⟨Units.mk0 r h.ne', h⟩
  let ψ : ℝ → ℂ := fun r => if h : 0 < r then (χ₀ (pos r h) : ℂ) else 1
  have hψ : ∀ r (h : 0 < r), ψ r = χ₀ (pos r h) := fun r h => by simp only [ψ, h, dite_true]
  have heval : ∀ r (h : 0 < r),
      (f : D.AdelicPoints → ℂ) (p.1 * KottwitzReal.scalarPoint σ (Units.mk0 r h.ne'), p.2) =
        ψ r * (f : D.AdelicPoints → ℂ) p := by
    intro r h
    have hk0 := (mem_characterVectors _ _ _).mp hf (pos r h)
    have hk := congrFun (congrArg Subtype.val hk0) p
    change (D.realTranslation _ (D.automorphicToSmooth C f) : D.AdelicPoints → ℂ) p =
      (χ₀ (pos r h) : ℂ) * (f : D.AdelicPoints → ℂ) p at hk
    rw [realTranslation_apply_coe] at hk
    rw [hψ r h]
    exact hk
  let v := D.realCoordinates p.1.realElement
  have hcoord : ∀ r (h : 0 < r), D.realCoordinates
      (p.1 * KottwitzReal.scalarPoint σ (Units.mk0 r h.ne')).realElement = r • v := by
    intro r h
    rw [realElement_mul_scalarPoint, map_smul, Units.val_mk0]
  have hcont : ContinuousOn ψ (Set.Ioi 0) := by
    intro r₀ hr₀
    obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := smoothFunctions_isSmoothIn (D.automorphicToSmooth C f) p.2
      (p.1 * KottwitzReal.scalarPoint σ (Units.mk0 r₀ (ne_of_gt hr₀)))
    rw [hcoord r₀ hr₀] at hg₀
    let W : Set ℝ := Set.Ioi 0 ∩ (fun r : ℝ => r • v) ⁻¹' Ω
    have hW : IsOpen W :=
      isOpen_Ioi.inter (hΩ.preimage (continuous_id.smul continuous_const))
    have hr₀W : r₀ ∈ W := ⟨hr₀, hg₀⟩
    have hon : ContinuousOn (fun r : ℝ => F (r • v) / (f : D.AdelicPoints → ℂ) p) W :=
      (hF.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        (fun r hr => hr.2)).div_const _
    have heq : Set.EqOn ψ (fun r : ℝ => F (r • v) / (f : D.AdelicPoints → ℂ) p) W := by
      intro r hr
      have h1 := hfF (p.1 * KottwitzReal.scalarPoint σ (Units.mk0 r (ne_of_gt hr.1)))
        (by rw [hcoord r hr.1]; exact hr.2)
      rw [hcoord r hr.1] at h1
      change (f : D.AdelicPoints → ℂ) _ = _ at h1
      rw [heval r hr.1] at h1
      show ψ r = F (r • v) / (f : D.AdelicPoints → ℂ) p
      rw [← h1, mul_div_cancel_right₀ _ hp]
    exact ((hon.congr heq).continuousAt (hW.mem_nhds hr₀W)).continuousWithinAt
  have h1 : ψ 1 = 1 := by
    rw [hψ 1 one_pos]
    have : pos 1 one_pos = 1 := Subtype.ext (Units.ext rfl)
    rw [this, _root_.map_one, Units.val_one]
  have hmul : ∀ r t, 0 < r → 0 < t → ψ (r * t) = ψ r * ψ t := by
    intro r t hr ht
    rw [hψ (r * t) (mul_pos hr ht), hψ r hr, hψ t ht]
    have : pos (r * t) (mul_pos hr ht) = pos r hr * pos t ht := Subtype.ext (Units.ext rfl)
    rw [this, _root_.map_mul, Units.val_mul]
  obtain ⟨s, hs⟩ := Langlands.Analysis.exists_eq_cpow_of_continuous ψ hcont h1 hmul
  refine ⟨s, fun r => Units.ext ?_⟩
  have h := hs ((r : ℝˣ) : ℝ) r.property
  rw [hψ _ r.property] at h
  have hr : pos ((r : ℝˣ) : ℝ) r.property = r := Subtype.ext (Units.ext rfl)
  rw [hr] at h
  rw [positiveRealCpow_apply]
  exact h

end Langlands.Shimura.CentralSimpleUnitaryData
