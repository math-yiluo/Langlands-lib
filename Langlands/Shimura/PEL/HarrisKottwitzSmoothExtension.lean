import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization
import Langlands.Analysis.ContinuousCharacterReal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth extension from the Harris norm-one section -/

noncomputable section

open Set AlgHom
open scoped ContDiff TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G" => σ.Points ℝ
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)

/-- Local smoothness on the actual section, tested by local extensions in
the real algebra coordinates. -/
def IsSmoothOnNormOne (f : G₁ → ℂ) : Prop :=
  ∀ (d : ℕ) (b : B ≃ₗ[ℝ] (Fin d → ℝ)) (g₀ : G₁),
    ∃ (Ω : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℂ),
      IsOpen Ω ∧ b g₀.val.realElement ∈ Ω ∧ ContDiffOn ℝ ∞ F Ω ∧
      ∀ g : G₁, b g.val.realElement ∈ Ω → f g = F (b g.val.realElement)

private theorem scalarCentral_mul (a b : ℝˣ) :
    scalarCentral σ (a * b) = scalarCentral σ a * scalarCentral σ b :=
  Subtype.ext (map_mul (scalarPoint σ) a b)

private theorem exists_splitCentre_exponent (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ)) :
    ∃ z : ℂ, ∀ r : ℝˣ, 0 < (r : ℝ) →
      (χ (scalarCentral σ r) : ℂ) = Complex.exp (z * Real.log (r : ℝ)) := by
  let e (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have he : Continuous e := by
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, (Real.continuous_exp.inv₀ Real.exp_ne_zero).congr fun t => by
      simp [e]⟩
  obtain ⟨z, hz⟩ := Langlands.ContinuousCharacterReal.exists_eq_exp (hχ.comp he)
    (by
      have h : e 0 = 1 := Units.ext Real.exp_zero
      change (χ (scalarCentral σ (e 0)) : ℂ) = 1
      rw [h, show scalarCentral σ 1 = 1 from Subtype.ext (map_one (scalarPoint σ)), map_one]
      rfl)
    (fun t u => by
      have he' : e (t + u) = e t * e u := Units.ext (Real.exp_add t u)
      simp only [Function.comp_apply, he', scalarCentral_mul, map_mul, Units.val_mul])
  refine ⟨z, fun r hr => ?_⟩
  have h : e (Real.log (r : ℝ)) = r := Units.ext (Real.exp_log hr)
  simpa only [Function.comp_apply, h] using hz (Real.log (r : ℝ))

private theorem normalized_realElement (g : G) :
    (normalized σ g).val.realElement = (scale σ g : ℝ)⁻¹ • g.realElement := by
  change ((scalarPoint σ (scale σ g))⁻¹ * g).realElement = _
  rw [← map_inv, AlgebraInvolution.Points.realElement_mul]
  change algebraMap ℝ B (((scale σ g)⁻¹ : ℝˣ) : ℝ) * g.realElement = _
  rw [← Algebra.smul_def, Units.val_inv_eq_inv_val]

/-- A smooth section function extends smoothly when the split central
character is continuous. The multiplier is recovered from the real
algebra coordinates using a linear form taking `1` to `1`. -/
theorem isSmoothReal_extendFromNormOne
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1) (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (f : G₁ → ℂ) (hf : IsSmoothOnNormOne σ f) :
    σ.IsSmoothReal (extendFromNormOne σ χ f) := by
  obtain ⟨z, hz⟩ := exists_splitCentre_exponent σ χ hχ
  intro d b g₀
  obtain ⟨Ω, F, hΩ, h₀, hF, h⟩ := hf d b (normalized σ g₀)
  let t (y : Fin d → ℝ) := ℓ (b.symm y * (σ.baseChange ℝ) (b.symm y))
  let bil := ((LinearMap.mul ℝ B).compr₂ ℓ).compl₁₂ b.symm.toLinearMap
    ((σ.baseChange ℝ).linear.comp b.symm.toLinearMap)
  let T : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  have ht : ContDiff ℝ ∞ t := T.contDiff.clm_apply contDiff_id
  have htval (g : G) : t (b g.realElement) = (multiplier σ g : ℝ) := by
    have hg := ((σ.baseChange ℝ).mem_similitudes_iff g.val).mp g.property
    change g.realElement * (σ.baseChange ℝ) g.realElement = algebraMap ℝ B (multiplier σ g : ℝ) at hg
    change ℓ (b.symm (b g.realElement) * (σ.baseChange ℝ) (b.symm (b g.realElement))) = _
    rw [b.symm_apply_apply, hg, Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  let U := {y | t y ≠ 0}
  let q := fun y => Real.sqrt |t y|
  let a := fun y : Fin d → ℝ => (q y)⁻¹ • y
  have ha (g : G) : a (b g.realElement) = b (normalized σ g).val.realElement := by
    rw [normalized_realElement, map_smul]
    change (Real.sqrt |t (b g.realElement)|)⁻¹ • b g.realElement =
      (Real.sqrt |(multiplier σ g : ℝ)|)⁻¹ • b g.realElement
    rw [htval]
  have hU : IsOpen U := isOpen_ne_fun ht.continuous continuous_const
  have hq : ContDiffOn ℝ ∞ q U :=
    (ht.contDiffOn.abs (fun _ hy => hy)).sqrt (fun _ hy => abs_ne_zero.mpr hy)
  have hqp (y : Fin d → ℝ) (hy : y ∈ U) : 0 < q y := Real.sqrt_pos.mpr (abs_pos.mpr hy)
  have haU : ContDiffOn ℝ ∞ a U :=
    (hq.inv (fun y hy => (hqp y hy).ne')).smul contDiffOn_id
  let U' := U ∩ a ⁻¹' Ω
  have hU' : IsOpen U' := haU.continuousOn.isOpen_inter_preimage hU hΩ
  have h₀' : b g₀.realElement ∈ U' := by
    refine ⟨?_, ?_⟩
    · change t (b g₀.realElement) ≠ 0
      rw [htval]
      exact (multiplier σ g₀).ne_zero
    · show a (b g₀.realElement) ∈ Ω
      rw [ha]
      exact h₀
  let f' (y : Fin d → ℝ) := Complex.exp (z * Real.log (q y)) * F (a y)
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (q y)) U' :=
    Real.contDiffOn_log.comp (hq.mono Set.inter_subset_left)
      (fun y hy => (hqp y hy.1).ne')
  have hlogC : ContDiffOn ℝ ∞ (fun y => (Real.log (q y) : ℂ)) U' :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
  have hpart : ContDiffOn ℝ ∞ (fun y => Complex.exp (z * Real.log (q y))) U' :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_const.mul hlogC)
  refine ⟨U', f', hU', h₀', hpart.mul (hF.comp (haU.mono Set.inter_subset_left) ?_), ?_⟩
  · intro y hy
    exact hy.2
  · intro g hg
    have hqval : q (b g.realElement) = (scale σ g : ℝ) := by
      change Real.sqrt |t (b g.realElement)| = Real.sqrt |(multiplier σ g : ℝ)|
      rw [htval]
    have hl := h (normalized σ g) (by
      have h2 : a (b g.realElement) ∈ Ω := hg.2
      rwa [ha] at h2)
    unfold extendFromNormOne f'
    rw [hqval, ha, hz (scale σ g) (scale_mem_positiveRealScalars σ g), hl]

/-- Extend a smooth compactly supported section function to a test function
with the given positive split-centre covariance. -/
def TestFunction.ofNormOne
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1) (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (f : G₁ → ℂ) (hf : IsSmoothOnNormOne σ f) (hc : HasCompactSupport f) :
    TestFunction σ χ where
  toFun := extendFromNormOne σ χ f
  smooth := isSmoothReal_extendFromNormOne σ ℓ hℓ χ hχ f hf
  compact := by simpa only [extendFromNormOne_apply] using hc
  equivariant r g := extendFromNormOne_scalar_mul σ χ f r g

@[simp] theorem TestFunction.ofNormOne_apply
    (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1) (χ : Subgroup.center G →* ℂˣ)
    (hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ))
    (f : G₁ → ℂ) (hf : IsSmoothOnNormOne σ f) (hc : HasCompactSupport f) (g : G₁) :
    (TestFunction.ofNormOne σ ℓ hℓ χ hχ f hf hc).toFun g.val = f g :=
  extendFromNormOne_apply σ χ f g

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzReal

open NumberField Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)

/-- Every smooth compactly supported section function has a test-function
extension for the character of an irreducible algebraic coefficient. -/
def TestFunction.ofNormOne_coefficientCharacter (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (f : normOne σ → ℂ) (hf : IsSmoothOnNormOne σ f) (hc : HasCompactSupport f) :
    TestFunction σ χ := by
  let : Module.Finite ℚ A := D.finite_rat
  have hcentre : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hchar := (continuous_coefficientCharacter D ρ hirr χ hχ).comp hcentre
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let ℓ : B →ₗ[ℝ] ℝ :=
    { toFun := fun x => (D.realMatrixEquiv C x C.distinguished i i).re
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, Matrix.add_apply, Complex.add_re]
      map_smul' := fun r x => by
        simp only [map_smul, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, smul_eq_mul] }
  have hℓ : ℓ 1 = 1 := by
    change (D.realMatrixEquiv C 1 C.distinguished i i).re = 1
    rw [map_one, Pi.one_apply, Matrix.one_apply_eq, Complex.one_re]
  exact TestFunction.ofNormOne σ ℓ hℓ χ (Units.continuous_val.comp hchar) f hf hc

end Langlands.Shimura.KottwitzReal
