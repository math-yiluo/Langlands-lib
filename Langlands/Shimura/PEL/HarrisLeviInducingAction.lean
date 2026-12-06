import Langlands.Shimura.PEL.HarrisCompactLeviRetraction

/-! # The parabolic inducing action from a Harris compact Levi representation -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "hr" => Nat.succ_pos r

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "K" => harrisRealNormalizedLevi D C
local notation "Z" => Subgroup.center G
local notation "π" => harrisRealParabolicProjection D C
local notation "s" => harrisRealScaleUnit D C
local notation "ℓ" => harrisRealRelativeParameter D C
local notation "c" => harrisCompactLeviRetraction D C
local notation "z" => harrisRealLeviScalar D C
local notation "tw" => harrisRealRankOneTwist D C hr

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def scalarTwist {M : Type*} [Monoid M] (a : M →* ℂˣ) (δ : M →* (V →L[ℂ] V)) :
    M →* (V →L[ℂ] V) where
  toFun p := (a p : ℂ) • δ p
  map_one' := by simp
  map_mul' p u := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

private def centralScale : P →* Z where
  toFun p := scalarCentral σ (s p)
  map_one' := by
    rw [map_one (s)]
    exact Subtype.ext (map_one (scalarPoint σ))
  map_mul' p u := by
    rw [map_mul (s)]
    exact Subtype.ext (map_mul (scalarPoint σ) (s p) (s u))

omit [IsScalarTower E F A] in
private theorem scalarCentral_one : scalarCentral σ (1 : ℝˣ) = 1 :=
  Subtype.ext (map_one (scalarPoint σ))

/-- Inflate the normalized Levi action to the line stabilizer, with a central scalar
character and a complex relative twist. -/
def harrisLeviInducingAction (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) (w : ℂ) :
    P →* (V →L[ℂ] V) :=
  scalarTwist (χ.comp (centralScale D C) * tw w) (η.comp c)

theorem harrisLeviInducingAction_apply (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (p : P) (x : V) :
    harrisLeviInducingAction D C η χ w p x =
      ((χ (scalarCentral σ (s p)) : ℂ) * (tw w p : ℂ)) • η (c p) x := rfl

theorem isContinuousRepresentation_harrisLeviInducingAction
    (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) (w : ℂ)
    (hη : Langlands.Archimedean.IsContinuousRepresentation η) (hχ : Continuous χ) :
    Langlands.Archimedean.IsContinuousRepresentation (harrisLeviInducingAction D C η χ w) := by
  have hz : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hscalar : Continuous fun p : P => (χ (scalarCentral σ (s p)) : ℂ) :=
    Units.continuous_val.comp (hχ.comp (hz.comp (continuous_harrisRealScaleUnit D C)))
  have htw : Continuous fun p : P => (tw w p : ℂ) :=
    Units.continuous_val.comp (continuous_harrisRealRankOneTwist D C hr w)
  have hδ : Continuous fun p : P × V => η (c p.1) p.2 :=
    hη.comp (((continuous_harrisCompactLeviRetraction D C).comp continuous_fst).prodMk continuous_snd)
  change Continuous fun p : P × V => harrisLeviInducingAction D C η χ w p.1 p.2
  simp only [harrisLeviInducingAction_apply]
  exact ((hscalar.mul htw).comp continuous_fst).smul hδ

theorem differentiable_harrisLeviInducingAction (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (p : P) (x : V) :
    Differentiable ℂ (fun w : ℂ => harrisLeviInducingAction D C η χ w p x) := by
  simp only [harrisLeviInducingAction_apply]
  have hscalar : Differentiable ℂ (fun _ : ℂ => (χ (scalarCentral σ (s p)) : ℂ)) :=
    differentiable_const _
  exact (hscalar.mul (differentiable_harrisRealRankOneTwist D C hr p)).smul
    (differentiable_const _)

private theorem inducingAction_apply_parameter (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (p : P) (x : V) :
    harrisLeviInducingAction D C η χ w p x =
      ((χ (scalarCentral σ (s p)) : ℂ) * Complex.exp (w * ((ℓ p).toAdd : ℂ))) • η (c p) x := by
  rw [harrisLeviInducingAction_apply, harrisRealRankOneTwist_coe]
  rfl

theorem harrisLeviInducingAction_on_levi (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (p : K) (x : V) :
    harrisLeviInducingAction D C η χ w p.val x = η p x := by
  have h := (mem_harrisRealNormalizedLevi_iff D C p.val).mp p.property
  have hl : (ℓ p.val).toAdd = 0 := by
    rw [harrisRealRelativeParameter_eq_log, h.1.2, h.2, Units.val_one, Real.log_one, sub_zero]
  rw [inducingAction_apply_parameter, h.1.2, hl, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    harrisCompactLeviRetraction_subtype]
  rw [scalarCentral_one, map_one, Units.val_one, one_mul, one_smul]

theorem harrisLeviInducingAction_on_scalar (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (v : positiveRealScalars) (x : V) :
    harrisLeviInducingAction D C η χ w (z v.1) x = (χ (scalarCentral σ v.1) : ℂ) • x := by
  have hs : s (z v.1) = v.1 := scale_scalarPoint σ v
  rw [inducingAction_apply_parameter, hs, harrisRealRelativeParameter_scalar, toAdd_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, harrisCompactLeviRetraction_scalar,
    map_one, one_apply_eq_self]

theorem harrisLeviInducingAction_on_split (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (t : ℝ) (x : V) :
    harrisLeviInducingAction D C η χ w (harrisRealSplitPoint D C t) x =
      Complex.exp (w * (t : ℂ)) • x := by
  rw [harrisLeviInducingAction_apply, harrisRealScaleUnit_split, harrisRealSplitPoint_twist,
    harrisCompactLeviRetraction_split, map_one, one_apply_eq_self]
  rw [scalarCentral_one, map_one, Units.val_one, one_mul]

theorem harrisLeviInducingAction_on_kernel (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (w : ℂ) (p : P) (hp : π p = 1) (x : V) :
    harrisLeviInducingAction D C η χ w p x = x := by
  have hπ : π p = π 1 := hp.trans (map_one (π)).symm
  have hs := (harrisRealScaleUnit_eq_of_projection D C hπ).trans (map_one (s))
  have hl := (harrisRealRelativeParameter_eq_of_projection D C hπ).trans (map_one (ℓ))
  rw [inducingAction_apply_parameter, hs, hl, toAdd_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, harrisCompactLeviRetraction_eq_one_of_projection D C p hp,
    map_one, one_apply_eq_self]
  rw [scalarCentral_one, map_one, Units.val_one, one_smul]

theorem harrisLeviInducingAction_eq_of_compact (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (p : P) (hp : (p : G) ∈ harrisCompactFactor D C)
    (w w' : ℂ) : harrisLeviInducingAction D C η χ w p = harrisLeviInducingAction D C η χ w' p := by
  ext x
  rw [harrisLeviInducingAction_apply, harrisLeviInducingAction_apply,
    harrisRealRankOneTwist_eq_one_of_compact D C hr w p hp,
    harrisRealRankOneTwist_eq_one_of_compact D C hr w' p hp]

/-- The inducing action extends the compact Levi action and the scalar character.
It is the relative exponential on the split group and trivial on the unipotent kernel. -/
def HarrisLeviInducingActionStatement (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) : Prop :=
  ∀ (w : ℂ) (x : V),
    (∀ p : K, harrisLeviInducingAction D C η χ w p.val x = η p x) ∧
    (∀ v : positiveRealScalars,
      harrisLeviInducingAction D C η χ w (z v.1) x = (χ (scalarCentral σ v.1) : ℂ) • x) ∧
    (∀ t : ℝ, harrisLeviInducingAction D C η χ w (harrisRealSplitPoint D C t) x =
      Complex.exp (w * (t : ℂ)) • x) ∧
    (∀ p : P, π p = 1 → harrisLeviInducingAction D C η χ w p x = x)

theorem harrisLeviInducingActionStatement (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) :
    HarrisLeviInducingActionStatement D C η χ :=
  fun w x => ⟨fun p => harrisLeviInducingAction_on_levi D C η χ w p x,
    fun v => harrisLeviInducingAction_on_scalar D C η χ w v x,
    fun t => harrisLeviInducingAction_on_split D C η χ w t x,
    fun p hp => harrisLeviInducingAction_on_kernel D C η χ w p hp x⟩

end Langlands.Shimura.KottwitzReal
