import Langlands.Shimura.PEL.HarrisLeviInducingAction

/-! # The real central character of the Harris parabolic inducing action -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "τ" => AlgebraInvolution.baseChange σ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Z" => Subgroup.center G
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "K" => harrisRealNormalizedLevi D C
local notation "e" => D.realMatrixEquiv C
local notation "W" => harrisRealWittEvaluation D C
local notation "l" => harrisRealLeviRetraction D C
local notation "s" => harrisRealScaleUnit D C
local notation "ℓ" => harrisRealRelativeParameter D C
local notation "c" => harrisCompactLeviRetraction D C
local notation "zP" => harrisRealLeviScalar D C

/-- The centre of the real group, considered in the parabolic. -/
def harrisRealCentreInParabolic : Z →* P :=
  (Subgroup.subtype Z).codRestrict P fun z =>
    center_le_harrisRealIsotropicLineStabilizer D C hr z.property

private theorem witt_central_matrix (p : P) (hp : (p : G) ∈ Z) :
    W ((p : G).val.1 : B) ∈ Set.center Mat := by
  apply Semigroup.mem_center_iff.mpr
  intro U
  let V := (e).symm (fun _ => wittConjugation hab U)
  have hV : W V = U := by
    rw [harrisRealWittEvaluation_apply, show e V = _ from (e).apply_symm_apply _,
      AlgEquiv.symm_apply_apply]
  have h := (realElement_commute_of_mem_center D C ⟨(p : G), hp⟩ V).map (W)
  change W ((p : G).val.1 : B) * W V = W V * W ((p : G).val.1 : B) at h
  rw [hV] at h
  exact h.symm

private theorem levi_fixed_of_central (p : P) (hp : (p : G) ∈ Z) : l p = p := by
  let V := ((p : G).val.1 : B)
  have h := witt_central_matrix D C p hp
  rw [Matrix.center_eq_range] at h
  obtain ⟨α, hα⟩ := h
  apply Subtype.ext
  apply (τ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  change harrisRealLeviProjection D C V = V
  apply (e).injective
  funext i
  by_cases hi : i = C.distinguished
  · subst i
    apply (wittConjugation hab).symm.injective
    change W (harrisRealLeviProjection D C V) = W V
    rw [harrisRealLeviProjection_witt, ← hα]
    ext j k
    by_cases hjk : j = k
    · subst k
      simp [leviMatrixProjection_apply]
    · simp [leviMatrixProjection_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hjk]
  · exact harrisRealLeviProjection_other D C V i hi

private theorem relative_one_of_central (p : P) (hp : (p : G) ∈ Z) : ℓ p = 1 := by
  have h := congrArg (fun u : ℂˣ => (u : ℂ))
    (harrisRealRankOneTwist_eq_one_of_center D C hr 1 p hp)
  rw [harrisRealRankOneTwist_coe, one_mul, Units.val_one, ← Complex.ofReal_exp] at h
  apply (Multiplicative.toAdd : Multiplicative ℝ ≃ ℝ).injective
  apply Real.exp_injective
  rw [toAdd_one, Real.exp_zero]
  exact Complex.ofReal_injective h

private theorem compact_retraction_of_central (p : P) (hp : (p : G) ∈ Z) :
    (c p : P) = (zP (s p))⁻¹ * p := by
  have hscalar : l (zP ((s p)⁻¹)) = zP ((s p)⁻¹) :=
    levi_fixed_of_central D C _ (scalarCentral σ ((s p)⁻¹)).property
  change l (zP ((s p)⁻¹)) * l p * harrisRealLeviSplit D C ((ℓ p)⁻¹) = _
  rw [relative_one_of_central D C p hp, inv_one, map_one, mul_one, hscalar,
    levi_fixed_of_central D C p hp, map_inv]

/-- A central real point is the product of its positive scalar and a normalized
Levi point which is also central in the real group. -/
def HarrisLeviInducingCentreStatement : Prop :=
  ∀ z : Z,
    let p := harrisRealCentreInParabolic D C z
    let k := (((c p : K) : P) : G)
    k ∈ Z ∧ scalarPoint σ (s p) * k = z.val

theorem harrisLeviInducingCentreStatement : HarrisLeviInducingCentreStatement D C := by
  intro z
  let p := harrisRealCentreInParabolic D C z
  have h := congrArg (fun p : P => (p : G)) (compact_retraction_of_central D C p z.property)
  change (((c p : K) : P) : G) = (scalarPoint σ (s p))⁻¹ * z.val at h
  change (((c p : K) : P) : G) ∈ Z ∧
    scalarPoint σ (s p) * (((c p : K) : P) : G) = z.val
  rw [h]
  exact ⟨(Subgroup.center G).mul_mem
    ((Subgroup.center G).inv_mem (scalarCentral σ (s p)).property) z.property,
    mul_inv_cancel_left _ _⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem harrisLeviInducingAction_on_centre (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : ∀ (k : K) (hk : ((k.val : P) : G) ∈ Z) (x : V),
      η k x = (χ ⟨((k.val : P) : G), hk⟩ : ℂ) • x)
    (w : ℂ) (z : Z) (x : V) :
    harrisLeviInducingAction D C η χ w (harrisRealCentreInParabolic D C z) x =
      (χ z : ℂ) • x := by
  let p := harrisRealCentreInParabolic D C z
  obtain ⟨hk, hprod⟩ := harrisLeviInducingCentreStatement D C z
  change (((c p : K) : P) : G) ∈ Z at hk
  have hZ : scalarCentral σ (s p) * (⟨(((c p : K) : P) : G), hk⟩ : Z) = z :=
    Subtype.ext hprod
  change harrisLeviInducingAction D C η χ w p x = (χ z : ℂ) • x
  rw [harrisLeviInducingAction_apply,
    harrisRealRankOneTwist_eq_one_of_center D C hr w p z.property,
    Units.val_one, mul_one, hη (c p) hk x, smul_smul, ← Units.val_mul, ← map_mul, hZ]

end Langlands.Shimura.KottwitzReal
