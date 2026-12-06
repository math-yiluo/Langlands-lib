import Langlands.Shimura.PEL.HarrisLeviCompactPicture

/-! # Norms under the Harris norm-one inducing action -/

noncomputable section

open NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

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
local notation "G₁" => normOne σ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "P₁" => harrisNormOneLineStabilizer D C
local notation "K" => harrisRealNormalizedLevi D C
local notation "Z" => Subgroup.center G
local notation "s" => harrisRealScaleUnit D C
local notation "ι" => harrisNormOneLineStabilizerInclusion D C

/-- The central scalar character is trivial on the norm-one line stabilizer: its similitude
scale is `1`. -/
theorem harrisNormOneLineStabilizer_centralCharacter (χ : Z →* ℂˣ) (p : P₁) :
    (χ (scalarCentral σ (s (ι p))) : ℂ) = 1 := by
  have hs : s (ι p) = 1 := scale_normOne σ (p : G₁)
  have h1 : scalarCentral σ (s (ι p)) = 1 := by
    rw [hs]
    exact Subtype.ext (_root_.map_one (scalarPoint σ))
  rw [h1, _root_.map_one, Units.val_one]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- If the compact Levi action is isometric, the norm-one inducing action at the complex
parameter `w` multiplies norms by `exp(Re w · ℓ(p))`, where `ℓ` is the rank-one logarithmic
weight. -/
theorem norm_harrisNormOneInducingRep (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : ∀ (k : K) (x : V), ‖η k x‖ = ‖x‖) (w : ℂ) (p : P₁) (x : V) :
    ‖harrisNormOneInducingRep D C η χ w p x‖ =
      Real.exp (w.re * harrisRealRankOneLogWeight D C hr p.val.val) * ‖x‖ := by
  rw [harrisNormOneInducingRep_apply, harrisLeviInducingAction_apply, norm_smul, hη,
    harrisNormOneLineStabilizer_centralCharacter D C χ p, one_mul, harrisRealRankOneTwist_coe,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- The norm identity of the norm-one inducing action: for every isometric compact Levi action
`η`, central character `χ` and complex parameter `w`, the action of `p` multiplies norms by
`exp(Re w · ℓ(p))`. -/
def HarrisNormOneInducingNormStatement : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ), (∀ (k : K) (x : V), ‖η k x‖ = ‖x‖) →
    ∀ (w : ℂ) (p : P₁) (x : V),
      ‖harrisNormOneInducingRep D C η χ w p x‖ =
        Real.exp (w.re * harrisRealRankOneLogWeight D C hr p.val.val) * ‖x‖

theorem harrisNormOneInducingNormStatement : HarrisNormOneInducingNormStatement D C :=
  fun η χ hη w p x => norm_harrisNormOneInducingRep D C η χ hη w p x

/-- At a parameter with real part `r + 1`, the norm-one inducing action multiplies norms by
`exp((r + 1) ℓ(p))`. -/
theorem norm_harrisNormOneInducingRep_of_re (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : ∀ (k : K) (x : V), ‖η k x‖ = ‖x‖) {w : ℂ} (hw : w.re = ((r + 1 : ℕ) : ℝ))
    (p : P₁) (x : V) :
    ‖harrisNormOneInducingRep D C η χ w p x‖ =
      Real.exp (((r + 1 : ℕ) : ℝ) * harrisRealRankOneLogWeight D C hr p.val.val) * ‖x‖ := by
  rw [norm_harrisNormOneInducingRep D C η χ hη, hw]

end Langlands.Shimura.KottwitzReal
