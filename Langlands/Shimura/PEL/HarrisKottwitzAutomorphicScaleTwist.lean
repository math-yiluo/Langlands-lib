import Langlands.Algebra.EnvelopingCharacterShift
import Langlands.Shimura.PEL.HarrisKottwitzAutomorphicQuotient
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.Unitary.ClozelMultiplierNormSmooth

/-! # The scale character on smooth automorphic functions -/

noncomputable section

open NumberField
open scoped TensorProduct ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean Langlands.FiniteVectors Langlands.Shimura.KottwitzReal
  Langlands.Shimura.KottwitzGlobal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "ξ" => adelicScaleCharacter σ
local notation "ν" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real

variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem adelicScaleCharacter_real (g : D.rationalInvolution.Points ℝ) :
    ξ χ (g, 1) = χ (scalarCentral σ (scale σ g)) := by
  change χ (scalarCentral σ (scale σ g * (finiteScale σ 1).val⁻¹)) = _
  rw [_root_.map_one, OneMemClass.coe_one, inv_one, mul_one]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- In the logarithmic coordinate on the positive scalars, the scale character is exponential. -/
theorem exists_scaleCharacterExponent (hχ : Continuous χ) :
    ∃ c : ℂ, ∀ t : ℝ,
      (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ) = Complex.exp (c * t) := by
  let e (t : ℝ) : ℝˣ := (positiveRealScalarExp t).val
  have he : Continuous e := by
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, (Real.continuous_exp.inv₀ Real.exp_ne_zero).congr fun t => by
      simp [e, positiveRealScalarExp]⟩
  let : Module.Finite ℚ A := D.finite_rat
  have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  refine Langlands.ContinuousCharacterReal.exists_eq_exp
    (Units.continuous_val.comp (hχ.comp (hs.comp he))) ?_ ?_
  · have hOne : scalarCentral σ (e 0) = 1 := by
      rw [show e 0 = 1 from Units.ext Real.exp_zero]
      apply Subtype.ext
      change scalarPoint σ 1 = 1
      exact _root_.map_one _
    change (χ (scalarCentral σ (e 0)) : ℂ) = 1
    rw [hOne, _root_.map_one, Units.val_one]
  · intro s t
    have hAdd : e (s + t) = e s * e t := Units.ext (Real.exp_add s t)
    have hMul : scalarCentral σ (e (s + t)) =
        scalarCentral σ (e s) * scalarCentral σ (e t) := by
      rw [hAdd]
      exact Subtype.ext (_root_.map_mul (scalarPoint σ) _ _)
    change (χ (scalarCentral σ (e (s + t))) : ℂ) =
      (χ (scalarCentral σ (e s)) : ℂ) * (χ (scalarCentral σ (e t)) : ℂ)
    rw [hMul, _root_.map_mul, Units.val_mul]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The real part of an adelic scale character is smooth in the real algebra coordinates. -/
theorem isSmoothReal_adelicScaleCharacter (hχ : Continuous χ) :
    (σ).IsSmoothReal (fun g => (ξ χ (g, 1) : ℂ)) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hOne : (1 : ℝ ⊗[ℚ] A) ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    exact D.injective_algebraMap_real (by simpa only [_root_.map_one, _root_.map_zero] using h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hOne
  have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hconst : IsSmoothOnNormOne σ (fun _ => 1) := by
    intro _ _ _
    exact ⟨Set.univ, fun _ => 1, isOpen_univ, Set.mem_univ _, contDiffOn_const, fun _ _ => rfl⟩
  have h := isSmoothReal_extendFromNormOne σ ℓ hℓ χ
    (Units.continuous_val.comp (hχ.comp hs)) _ hconst
  convert h using 1
  funext g
  rw [adelicScaleCharacter_real, extendFromNormOne, mul_one]

/-- Pointwise multiplication by the adelic scale character on archimedean-smooth functions. -/
def adelicScaleTwistSmooth (hχ : Continuous χ) : D.smoothFunctions →ₗ[ℂ] D.smoothFunctions where
  toFun f := ⟨fun p => (ξ χ p : ℂ) * f.val p, by
    intro y d b g₀
    obtain ⟨U, H, hU, hgU, hH, hval⟩ := D.isSmoothReal_adelicScaleCharacter χ hχ d b g₀
    obtain ⟨V, F, hV, hgV, hF, hf⟩ := f.property y d b g₀
    let c := (ξ χ (1, y) : ℂ)
    refine ⟨U ∩ V, fun x => (H x * c) * F x, hU.inter hV, ⟨hgU, hgV⟩,
      ((hH.mono Set.inter_subset_left).mul contDiffOn_const).mul
        (hF.mono Set.inter_subset_right), ?_⟩
    intro g hg
    have hpair : (g, y) = (g, 1) * (1, y) := Prod.ext (mul_one g).symm (one_mul y).symm
    have hfg : f.val (g, y) = F (b g.realElement) := hf g hg.2
    have hHg : (ξ χ (g, 1) : ℂ) = H (b g.realElement) := hval g hg.1
    change (ξ χ (g, y) : ℂ) * f.val (g, y) = (H (b g.realElement) * c) * F (b g.realElement)
    rw [hfg, hpair, _root_.map_mul, Units.val_mul, hHg]⟩
  map_add' f g := Subtype.ext (funext fun p => mul_add (ξ χ p : ℂ) (f.val p) (g.val p))
  map_smul' c f := Subtype.ext (funext fun p => mul_left_comm (ξ χ p : ℂ) c (f.val p))

/-- The differential of a scale character with logarithmic exponent `c`. -/
def adelicScaleLieCharacter (c : ℂ) : D.complexLieAlgebra →ₗ[ℂ] ℂ :=
  c • D.clozelMultiplierLieCharacter C 1

omit [IsScalarTower ℚ F A] in
theorem adelicScaleLieCharacter_tmul (c s : ℂ) (X : D.realLieAlgebra) :
    D.adelicScaleLieCharacter C c (s ⊗ₜ[ℝ] X) = s * (c * ((ν X : ℂ) / 2)) := by
  change c * D.clozelMultiplierLieCharacter C 1 (s ⊗ₜ[ℝ] X) = _
  rw [D.clozelMultiplierLieCharacter_tmul C]
  push_cast
  ring

omit [IsScalarTower ℚ F A] in
theorem adelicScaleLieCharacter_lie (c : ℂ) (X Y : D.complexLieAlgebra) :
    D.adelicScaleLieCharacter C c ⁅X, Y⁆ = 0 := by
  change c * D.clozelMultiplierLieCharacter C 1 ⁅X, Y⁆ = 0
  rw [D.clozelMultiplierLieCharacter_lie C, mul_zero]

variable {c : ℂ}
variable (hc : ∀ t : ℝ,
  (χ (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ) =
    Complex.exp (c * t))

include hc in
omit [IsScalarTower ℚ F A] in
/-- The real exponential differentiates the scale character to the multiplier functional. -/
theorem hasDerivAt_adelicScaleCharacter_exp (X : D.realLieAlgebra) :
    HasDerivAt (fun t : ℝ => (ξ χ (D.pointsExp C (t • X), 1) : ℂ))
      (D.adelicScaleLieCharacter C c ((1 : ℂ) ⊗ₜ[ℝ] X)) 0 := by
  let a := ν X / 2
  have hscale (t : ℝ) :
      scale σ (D.pointsExp C (t • X)) = (positiveRealScalarExp (t * a)).val := by
    apply Units.ext
    change Real.sqrt |Real.exp (ν (t • X))| = Real.exp (t * a)
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_half, _root_.map_smul, smul_eq_mul]
    congr 1
    dsimp [a]
    ring
  have hcurve (t : ℝ) :
      (ξ χ (D.pointsExp C (t • X), 1) : ℂ) = Complex.exp ((t : ℂ) * (c * (a : ℂ))) := by
    rw [adelicScaleCharacter_real, hscale, hc]
    push_cast
    ring_nf
  simp_rw [hcurve]
  have hreal := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id 0)
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := hreal
  rw [D.adelicScaleLieCharacter_tmul C, one_mul]
  have ha : (a : ℂ) = (ν X : ℂ) / 2 := by simp [a]
  simpa only [ha, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
    (hd.mul_const (c * (a : ℂ))).cexp

variable (hχ : Continuous χ)

omit [IsScalarTower ℚ F A] in
include hc in
set_option maxHeartbeats 1100000 in
private theorem smoothDerivative_adelicScaleTwistSmooth
    (X : D.realLieAlgebra) (f : D.smoothFunctions) :
    D.smoothDerivative C X (D.adelicScaleTwistSmooth χ hχ f) =
      D.adelicScaleTwistSmooth χ hχ (D.smoothDerivative C X f +
        D.adelicScaleLieCharacter C c ((1 : ℂ) ⊗ₜ[ℝ] X) • f) := by
  apply Subtype.ext
  funext p
  let a := D.adelicScaleLieCharacter C c ((1 : ℂ) ⊗ₜ[ℝ] X)
  let f₁ (t : ℝ) := f.val (p.1 * D.pointsExp C (t • X), p.2)
  let χ₁ (t : ℝ) := (ξ χ (D.pointsExp C (t • X), 1) : ℂ)
  let Y := D.rightDerivative C X (fun x => f.val (x, p.2)) p.1
  obtain ⟨Ω, F, hΩ, hg, hF, hloc⟩ := smoothFunctions_isSmoothIn f p.2 p.1
  have hd := hasDerivAt_of_localModel (C := C) hΩ hF hloc X hg
  have hf : HasDerivAt f₁ Y 0 := by
    change HasDerivAt f₁ _ 0 at hd
    rw [← D.rightDerivative_eq_of_localModel hΩ hF hloc X hg] at hd
    exact hd
  have hχ₁ : HasDerivAt χ₁ a 0 := D.hasDerivAt_adelicScaleCharacter_exp C χ hc X
  have hx0 : D.pointsExp C ((0 : ℝ) • X) = 1 := by rw [zero_smul, D.pointsExp_zero]
  have hF0 : f₁ 0 = f.val p := by
    change f.val (p.1 * D.pointsExp C ((0 : ℝ) • X), p.2) = _
    rw [hx0, mul_one]
  have hχ0 : χ₁ 0 = 1 := by
    change (ξ χ (D.pointsExp C ((0 : ℝ) • X), 1) : ℂ) = _
    rw [hx0, show ((1, 1) : D.AdelicPoints) = 1 from rfl, _root_.map_one, Units.val_one]
  have hprod := (hχ₁.mul hf).const_mul (ξ χ p : ℂ)
  rw [hF0, hχ0, one_mul, add_comm] at hprod
  have hfun (t : ℝ) :
      (D.adelicScaleTwistSmooth χ hχ f).val (p.1 * D.pointsExp C (t • X), p.2) =
        (ξ χ p : ℂ) * (χ₁ t * f₁ t) := by
    change (ξ χ (p.1 * D.pointsExp C (t • X), p.2) : ℂ) * f₁ t = _
    have hp : (p.1 * D.pointsExp C (t • X), p.2) =
        p * (D.pointsExp C (t • X), 1) := by
      rw [Prod.mul_def, mul_one]
    rw [hp, _root_.map_mul, Units.val_mul, mul_assoc]
  change deriv (fun t : ℝ =>
    (D.adelicScaleTwistSmooth χ hχ f).val (p.1 * D.pointsExp C (t • X), p.2)) 0 =
      (ξ χ p : ℂ) * (Y + a * f.val p)
  simp_rw [hfun]
  exact hprod.deriv

omit [IsScalarTower ℚ F A] in
include hc in
set_option maxHeartbeats 1100000 in
/-- The scale twist shifts the complexified Lie action by the scalar differential. -/
theorem smoothLie_adelicScaleTwistSmooth (X : D.complexLieAlgebra) (f : D.smoothFunctions) :
    D.smoothLie C X (D.adelicScaleTwistSmooth χ hχ f) =
      D.adelicScaleTwistSmooth χ hχ
        (D.smoothLie C X f + D.adelicScaleLieCharacter C c X • f) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, add_smul]
    abel
  | tmul s X =>
    have hs : s ⊗ₜ[ℝ] X = s • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [hs, map_smul, LinearMap.smul_apply, D.smoothLie_tmul C, one_smul,
      D.smoothDerivative_adelicScaleTwistSmooth C χ hc hχ]
    rw [← (D.adelicScaleTwistSmooth χ hχ).map_smul, smul_add, smul_smul, smul_eq_mul]

include hc in
private theorem centerAction_adelicScaleTwistSmooth (z : D.EnvelopingCenter)
    (f : D.smoothFunctions) :
    D.centerAction C z (D.adelicScaleTwistSmooth χ hχ f) =
      D.adelicScaleTwistSmooth χ hχ (D.centerAction C
        (Algebra.EnvelopingCharacterShift.centerShift (D.adelicScaleLieCharacter C c)
          (D.adelicScaleLieCharacter_lie C c) z) f) := by
  let T := D.adelicScaleTwistSmooth χ hχ
  let μ := D.adelicScaleLieCharacter C c
  let R := Module.End ℂ D.smoothFunctions
  have hT (X : D.complexLieAlgebra) : D.smoothLie C X * T =
      T * (D.smoothLie C X + algebraMap ℂ R (μ X)) := by
    apply LinearMap.ext
    intro g
    change D.smoothLie C X (T g) = T (D.smoothLie C X g + μ X • g)
    exact D.smoothLie_adelicScaleTwistSmooth C χ hc hχ X g
  have hz := Algebra.EnvelopingCharacterShift.lift_mul_eq_mul_lift_shift
    (D.smoothLie C) T μ (D.adelicScaleLieCharacter_lie C c) hT z.val
  exact LinearMap.congr_fun hz f

include hc in
private theorem isCenterFinite_adelicScaleTwistSmooth {f : D.smoothFunctions}
    (hf : D.IsCenterFinite C f) : D.IsCenterFinite C (D.adelicScaleTwistSmooth χ hχ f) := by
  let ρ := (D.centerAction C).toMonoidHom
  let T := D.adelicScaleTwistSmooth χ hχ
  let : Module.Finite ℂ (orbitSpan ρ f) := hf
  change Module.Finite ℂ (orbitSpan ρ (T f))
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan ρ f).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  change D.centerAction C z (T f) ∈ (orbitSpan ρ f).map T
  rw [D.centerAction_adelicScaleTwistSmooth C χ hc hχ]
  exact Submodule.mem_map_of_mem (action_mem_orbitSpan ρ _ f)

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Right translation of the twisted function introduces the scale character of the translator. -/
theorem smoothTranslation_adelicScaleTwistSmooth (g : D.AdelicPoints)
    (f : D.smoothFunctions) :
    D.smoothTranslation g (D.adelicScaleTwistSmooth χ hχ f) =
      (ξ χ g : ℂ) • D.adelicScaleTwistSmooth χ hχ (D.smoothTranslation g f) := by
  apply Subtype.ext
  funext p
  change (ξ χ (p * g) : ℂ) * f.val (p * g) =
    (ξ χ g : ℂ) * ((ξ χ p : ℂ) * f.val (p * g))
  rw [_root_.map_mul, Units.val_mul]
  ac_rfl

omit [IsScalarTower ℚ F A] in
private theorem isFiniteVector_adelicScaleTwistSmooth {f : D.smoothFunctions}
    (hf : IsFiniteVector (D.archimedeanTranslation C) f) :
    IsFiniteVector (D.archimedeanTranslation C) (D.adelicScaleTwistSmooth χ hχ f) := by
  let ρ := D.archimedeanTranslation C
  let T := D.adelicScaleTwistSmooth χ hχ
  let : Module.Finite ℂ (orbitSpan ρ f) := hf
  change Module.Finite ℂ (orbitSpan ρ (T f))
  apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan ρ f).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change D.smoothTranslation (k.val, 1) (T f) ∈ (orbitSpan ρ f).map T
  rw [D.smoothTranslation_adelicScaleTwistSmooth χ hχ]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (action_mem_orbitSpan ρ k f))

private theorem mem_smoothAutomorphicForms_adelicScaleTwistSmooth {f : D.smoothFunctions}
    (hf : f ∈ D.smoothAutomorphicForms C) :
    D.adelicScaleTwistSmooth χ hχ f ∈ D.smoothAutomorphicForms C := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨hr, ⟨K, hK⟩, harch, hcenter⟩ := (D.mem_smoothAutomorphicForms_iff C f).mp hf
  obtain ⟨c, hc⟩ := D.exists_scaleCharacterExponent χ hχ
  refine (D.mem_smoothAutomorphicForms_iff C _).mpr
    ⟨?_, ⟨K, ?_⟩, D.isFiniteVector_adelicScaleTwistSmooth C χ hχ harch,
      D.isCenterFinite_adelicScaleTwistSmooth C χ hc hχ hcenter⟩
  · intro γ p
    change (ξ χ (D.rationalDiagonal γ * p) : ℂ) * f.val (D.rationalDiagonal γ * p) =
      (ξ χ p : ℂ) * f.val p
    have hγ : ξ χ (D.rationalDiagonal γ) = 1 := adelicScaleCharacter_rational σ χ γ
    rw [hr γ p, _root_.map_mul, hγ, one_mul]
  · intro u hu p
    change (ξ χ (p.1, p.2 * u) : ℂ) * f.val (p.1, p.2 * u) =
      (ξ χ p : ℂ) * f.val p
    have hξ : ξ χ (1, u) = 1 := le_finiteScaleTwistCharacter_ker_of_compact σ χ K.isCompact hu
    rw [hK u hu p, show (p.1, p.2 * u) = p * (1, u) by rw [Prod.mul_def, mul_one],
      _root_.map_mul, hξ, mul_one]

/-- The adelic scale character acts by pointwise multiplication on the automorphic forms. -/
def automorphicAdelicScaleTwist : Module.End ℂ (D.automorphicForms C) :=
  D.automorphicOperator C (D.adelicScaleTwistSmooth χ hχ)
    (fun _ hf => D.mem_smoothAutomorphicForms_adelicScaleTwistSmooth C χ hχ hf)

theorem automorphicAdelicScaleTwist_apply (f : D.automorphicForms C) (p : D.AdelicPoints) :
    (D.automorphicAdelicScaleTwist C χ hχ f).val p = (ξ χ p : ℂ) * f.val p :=
  rfl

theorem automorphicKAction_automorphicAdelicScaleTwist (k : D.archimedeanCentralizer C)
    (f : D.automorphicForms C) :
    D.automorphicKAction C k (D.automorphicAdelicScaleTwist C χ hχ f) =
      (ξ χ (k.val, 1) : ℂ) • D.automorphicAdelicScaleTwist C χ hχ (D.automorphicKAction C k f) := by
  apply D.automorphicToSmooth_injective C
  simp only [LinearMap.map_smul, automorphicAdelicScaleTwist,
    automorphicToSmooth_automorphicKAction, automorphicToSmooth_automorphicOperator]
  exact D.smoothTranslation_adelicScaleTwistSmooth χ hχ (k.val, 1) _

/-- The scale twist multiplies the finite action by the finite scale character. -/
theorem automorphicFiniteAction_automorphicAdelicScaleTwist
    (g : D.rationalInvolution.FiniteAdelicPoints) (f : D.automorphicForms C) :
    D.automorphicFiniteAction C g (D.automorphicAdelicScaleTwist C χ hχ f) =
      (finiteScaleTwistCharacter σ χ g : ℂ) •
        D.automorphicAdelicScaleTwist C χ hχ (D.automorphicFiniteAction C g f) := by
  apply D.automorphicToSmooth_injective C
  simp only [LinearMap.map_smul, automorphicAdelicScaleTwist,
    automorphicToSmooth_automorphicFiniteAction, automorphicToSmooth_automorphicOperator]
  exact D.smoothTranslation_adelicScaleTwistSmooth χ hχ (1, g) _

include hc in
/-- The scale twist shifts the automorphic Lie action by the differential of the character. -/
theorem automorphicLie_automorphicAdelicScaleTwist (X : D.complexLieAlgebra)
    (f : D.automorphicForms C) :
    D.automorphicLie C X (D.automorphicAdelicScaleTwist C χ hχ f) =
      D.automorphicAdelicScaleTwist C χ hχ
        (D.automorphicLie C X f + D.adelicScaleLieCharacter C c X • f) := by
  apply D.automorphicToSmooth_injective C
  simp only [automorphicAdelicScaleTwist, automorphicToSmooth_automorphicLie,
    automorphicToSmooth_automorphicOperator, LinearMap.map_add, LinearMap.map_smul]
  simpa only [LinearMap.map_add, LinearMap.map_smul] using
    D.smoothLie_adelicScaleTwistSmooth C χ hc hχ X (D.automorphicToSmooth C f)

theorem automorphicAdelicScaleTwist_inv_apply (f : D.automorphicForms C) :
    D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv
        (D.automorphicAdelicScaleTwist C χ hχ f) = f := by
  apply Subtype.ext
  funext p
  simp only [automorphicAdelicScaleTwist_apply, adelicScaleCharacter, MonoidHom.comp_apply,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← mul_assoc,
    inv_mul_cancel₀ (Units.ne_zero _), one_mul]

/-- Multiplication by the inverse scale character gives the prescribed inverse scalar action
on forms invariant under the positive real scalars. -/
def inverseAdelicScaleTwist :
    D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1 →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C)
        (inversePositiveScaleCharacter σ χ) :=
  ((D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv).comp
    (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1).subtype).codRestrict _ <|
    fun f r => by
      let k := D.positiveRealScalarStabilizer C r
      have hfr : D.automorphicKAction C k f.val = f.val := by
        have h := f.property r
        change D.automorphicKAction C k f.val = ((1 : ℂˣ) : ℂ) • f.val at h
        simpa only [Units.val_one, one_smul] using h
      change D.automorphicKAction C k (D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv f.val) =
        (ξ χ⁻¹ (k.val, 1) : ℂ) • D.automorphicAdelicScaleTwist C χ⁻¹ hχ.inv f.val
      rw [D.automorphicKAction_automorphicAdelicScaleTwist C χ⁻¹ hχ.inv k, hfr]

end Langlands.Shimura.CentralSimpleUnitaryData
