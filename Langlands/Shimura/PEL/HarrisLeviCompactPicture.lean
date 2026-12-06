import Langlands.Shimura.PEL.HarrisLeviInducingAction
import Langlands.Shimura.PEL.HarrisNormOneMaximalCompact
import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTwist

/-! # The compact picture of Harris parabolic induction on the norm-one group -/

noncomputable section

open NumberField ContRepresentation
open Langlands.Archimedean
open scoped Classical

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
local notation "K" => harrisRealNormalizedLevi D C
local notation "Z" => Subgroup.center G
local notation "Kc" => harrisNormOneCompact D C
local notation "K₀" => harrisCompactFactor D C
local notation "ℓ" => harrisRealRelativeParameter D C

/-- The isotropic-line stabilizer in the signed norm-one group `|ν| = 1`. -/
def harrisNormOneLineStabilizer : Subgroup G₁ :=
  (P).comap (G₁).subtype

local notation "P₁" => harrisNormOneLineStabilizer D C

theorem isClosed_harrisNormOneLineStabilizer : IsClosed (P₁ : Set G₁) :=
  (isClosed_harrisRealIsotropicLineStabilizer D C hr).preimage continuous_subtype_val

theorem mem_harrisCompactFactor_of_mem_harrisNormOneCompact (k : G₁) (hk : k ∈ Kc) :
    (k : G) ∈ K₀ :=
  ⟨hk, multiplier_eq_one_of_mem D C k.val hk k.property⟩

private theorem mem_normOne_of_mem_harrisCompactFactor (k : G) (hk : k ∈ K₀) : k ∈ G₁ := by
  have h : multiplier σ k = 1 := hk.2
  change (multiplier σ k) ^ 2 = 1
  rw [h, one_pow]

/-- The signed norm-one group is the product of its line stabilizer and `K_c`. -/
theorem harrisNormOneLineStabilizer_mul_surjective :
    Function.Surjective fun a : P₁ × Kc => (a.1 : G₁) * (a.2 : G₁) := by
  intro g
  obtain ⟨p, k, hp, hk, he⟩ :=
    exists_isotropicLineStabilizer_mul_harrisCompactFactor D C hr (g : G)
  have hk₁ : k ∈ G₁ := mem_normOne_of_mem_harrisCompactFactor D C k hk
  have hp₁ : p ∈ G₁ := by
    have hpk : p = (g : G) * k⁻¹ := by rw [he, mul_inv_cancel_right]
    rw [hpk]
    exact (G₁).mul_mem g.property ((G₁).inv_mem hk₁)
  refine ⟨(⟨⟨p, hp₁⟩, hp⟩, ⟨⟨k, hk₁⟩, hk.1⟩), ?_⟩
  exact Subtype.ext he.symm

/-- The inclusion of the norm-one line stabilizer into the line stabilizer. -/
def harrisNormOneLineStabilizerInclusion : P₁ →* P where
  toFun p := ⟨(p : G₁).val, p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "ι" => harrisNormOneLineStabilizerInclusion D C

theorem continuous_harrisNormOneLineStabilizerInclusion : Continuous (ι) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The relative logarithm on the norm-one line stabilizer, as a one-dimensional coordinate. -/
def harrisNormOneRelativeLog : P₁ →ₜ* Multiplicative (Fin 1 → ℝ) where
  toFun p := Multiplicative.ofAdd fun _ => (ℓ (ι p)).toAdd
  map_one' := by
    rw [_root_.map_one, _root_.map_one, toAdd_one]
    rfl
  map_mul' p q := by
    rw [_root_.map_mul, _root_.map_mul, toAdd_mul]
    rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun _ =>
    continuous_toAdd.comp ((continuous_harrisRealRelativeParameter D C).comp
      (continuous_harrisNormOneLineStabilizerInclusion D C)))

theorem harrisNormOneRelativeLog_apply (p : P₁) (i : Fin 1) :
    (harrisNormOneRelativeLog D C p).toAdd i = (ℓ (ι p)).toAdd := rfl

/-- The relative logarithm vanishes on the compact intersection. -/
theorem harrisNormOneRelativeLog_compact (m : (P₁ ⊓ Kc : Subgroup G₁)) :
    harrisNormOneRelativeLog D C (Subgroup.inclusion inf_le_left m) = 1 := by
  have hk := mem_harrisCompactFactor_of_mem_harrisNormOneCompact D C m.val m.property.2
  have h := harrisRealRankOneLogWeight_mul_right D C hr 1 (m : G₁).val hk
  rw [one_mul, harrisRealRankOneLogWeight_one] at h
  apply Multiplicative.toAdd.injective
  funext i
  exact h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The inducing action at relative parameter `w` on the norm-one line stabilizer. -/
def harrisNormOneInducingRep (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) (w : ℂ) :
    ContRepresentation ℂ P₁ V :=
  .ofMonoidHom ((harrisLeviInducingAction D C η χ w).comp (ι))

theorem harrisNormOneInducingRep_apply (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) (w : ℂ)
    (p : P₁) (x : V) :
    harrisNormOneInducingRep D C η χ w p x = harrisLeviInducingAction D C η χ w (ι p) x := rfl

/-- The parameter-independent action of the compact intersection. -/
def harrisNormOneCompactInducingRep (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) :
    ContRepresentation ℂ (P₁ ⊓ Kc : Subgroup G₁) V :=
  .ofMonoidHom ((harrisLeviInducingAction D C η χ 0).comp
    ((ι).comp (Subgroup.inclusion inf_le_left)))

theorem harrisNormOneCompactInducingRep_eq (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) (w : ℂ)
    (m : (P₁ ⊓ Kc : Subgroup G₁)) :
    harrisNormOneCompactInducingRep D C η χ m =
      harrisNormOneInducingRep D C η χ w (Subgroup.inclusion inf_le_left m) := by
  change harrisLeviInducingAction D C η χ 0 (ι (Subgroup.inclusion inf_le_left m)) =
    harrisLeviInducingAction D C η χ w (ι (Subgroup.inclusion inf_le_left m))
  exact harrisLeviInducingAction_eq_of_compact D C η χ (ι (Subgroup.inclusion inf_le_left m))
    (mem_harrisCompactFactor_of_mem_harrisNormOneCompact D C m.val m.property.2) 0 w

theorem continuous_harrisNormOneInducingRep (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : IsContinuousRepresentation η) (hχ : Continuous χ) (w : ℂ) :
    Continuous fun x : P₁ × V => harrisNormOneInducingRep D C η χ w x.1 x.2 := by
  have h : Continuous fun y : P × V => harrisLeviInducingAction D C η χ w y.1 y.2 :=
    isContinuousRepresentation_harrisLeviInducingAction D C η χ w hη hχ
  change Continuous ((fun y : P × V => harrisLeviInducingAction D C η χ w y.1 y.2) ∘
    fun x : P₁ × V => (ι x.1, x.2))
  exact h.comp (((continuous_harrisNormOneLineStabilizerInclusion D C).comp continuous_fst).prodMk
    continuous_snd)

/-- The exponential twist by `z` shifts the relative parameter by `z 0`. -/
theorem coinductionExponentialTwist_harrisNormOneInducingRep (η : K →* (V →L[ℂ] V))
    (χ : Z →* ℂˣ) (w : ℂ) (z : Fin 1 → ℂ) :
    coinductionExponentialTwist (harrisNormOneInducingRep D C η χ w)
        (harrisNormOneRelativeLog D C) z =
      harrisNormOneInducingRep D C η χ (w + z 0) := by
  apply DFunLike.coe_injective
  funext p
  ext x
  have hL : ((ℓ (ι p)).toAdd : ℂ) = (harrisRealRankOneLogWeight D C hr (ι p : G) : ℂ) := rfl
  rw [coinductionExponentialTwist_apply, coinductionTwistFactor, Fin.sum_univ_one,
    harrisNormOneRelativeLog_apply, harrisNormOneInducingRep_apply, harrisNormOneInducingRep_apply,
    harrisLeviInducingAction_apply, harrisLeviInducingAction_apply,
    harrisRealRankOneTwist_coe, harrisRealRankOneTwist_coe, smul_smul, hL]
  congr 1
  rw [add_mul, Complex.exp_add]
  ring

/-- The compact picture of the Harris parabolic induction: the norm-one line stabilizer is closed
and complements `K_c`, the relative logarithm vanishes on their intersection, each inducing action
is jointly continuous and restricts to the common action of the intersection, and the exponential
twist at `z` shifts the relative parameter by `z 0`. -/
def HarrisLeviCompactPictureStatement (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) : Prop :=
  IsClosed (P₁ : Set G₁) ∧
    Function.Surjective (fun a : P₁ × Kc => (a.1 : G₁) * (a.2 : G₁)) ∧
    (∀ m : (P₁ ⊓ Kc : Subgroup G₁),
      harrisNormOneRelativeLog D C (Subgroup.inclusion inf_le_left m) = 1) ∧
    (IsContinuousRepresentation η → Continuous χ → ∀ w : ℂ,
      Continuous fun x : P₁ × V => harrisNormOneInducingRep D C η χ w x.1 x.2) ∧
    (∀ (w : ℂ) (m : (P₁ ⊓ Kc : Subgroup G₁)),
      harrisNormOneCompactInducingRep D C η χ m =
        harrisNormOneInducingRep D C η χ w (Subgroup.inclusion inf_le_left m)) ∧
    ∀ (w : ℂ) (z : Fin 1 → ℂ),
      coinductionExponentialTwist (harrisNormOneInducingRep D C η χ w)
          (harrisNormOneRelativeLog D C) z =
        harrisNormOneInducingRep D C η χ (w + z 0)

theorem harrisLeviCompactPictureStatement (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) :
    HarrisLeviCompactPictureStatement D C η χ :=
  ⟨isClosed_harrisNormOneLineStabilizer D C, harrisNormOneLineStabilizer_mul_surjective D C,
    harrisNormOneRelativeLog_compact D C,
    fun hη hχ w => continuous_harrisNormOneInducingRep D C η χ hη hχ w,
    fun w m => harrisNormOneCompactInducingRep_eq D C η χ w m,
    fun w z => coinductionExponentialTwist_harrisNormOneInducingRep D C η χ w z⟩

section CompactPicture

attribute [local instance] AlgebraInvolution.points_t2Space

variable [Module.Finite ℚ A]

/-- The sections on `K_c` for the compact picture of the Harris parabolic induction. -/
abbrev HarrisLeviCompactSections (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ) :=
  (harrisNormOneCompactInducingRep D C η χ).coindV (subgroupInclusionHom inf_le_right)

/-- The action of the signed norm-one group in the compact picture of the parabolic induction
from `η` and `χ` at base parameter `w`, twisted by `z`. -/
def harrisLeviCompactPicture (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : IsContinuousRepresentation η) (hχ : Continuous χ) (w : ℂ) (z : Fin 1 → ℂ) :
    ContRepresentation ℂ G₁ (HarrisLeviCompactSections D C η χ) :=
  coinducedExponentialTwistCompact (harrisNormOneCompactInducingRep_eq D C η χ w)
    (harrisNormOneLineStabilizer_mul_surjective D C) (harrisNormOneRelativeLog D C)
    (harrisNormOneRelativeLog_compact D C) (isClosed_harrisNormOneLineStabilizer D C)
    (isCompact_harrisNormOneCompact D C) (continuous_harrisNormOneInducingRep D C η χ hη hχ w) z

/-- If `kg = pk'` with `p` in the line stabilizer and `k'` in `K_c`, the translated section takes
the value at `k'` acted on by `p` at parameter `w + z 0`. -/
theorem harrisLeviCompactPicture_apply_of_mul (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : IsContinuousRepresentation η) (hχ : Continuous χ) (w : ℂ) (z : Fin 1 → ℂ)
    (f : HarrisLeviCompactSections D C η χ) (g : G₁) (k : Kc) (p : P₁) (k' : Kc)
    (he : (p : G₁) * (k' : G₁) = (k : G₁) * g) :
    (harrisLeviCompactPicture D C η χ hη hχ w z g f).val k =
      harrisLeviInducingAction D C η χ (w + z 0) (ι p) (f.val k') := by
  rw [harrisLeviCompactPicture, coinducedExponentialTwistCompact_apply_of_mul _ _ _ _ _ _ _ z f g
    k p k' he, ← coinductionExponentialTwist_apply,
    coinductionExponentialTwist_harrisNormOneInducingRep]
  rfl

theorem continuous_harrisLeviCompactPicture_orbit (η : K →* (V →L[ℂ] V)) (χ : Z →* ℂˣ)
    (hη : IsContinuousRepresentation η) (hχ : Continuous χ) (w : ℂ) (z : Fin 1 → ℂ)
    (f : HarrisLeviCompactSections D C η χ) :
    Continuous fun g => harrisLeviCompactPicture D C η χ hη hχ w z g f :=
  continuous_coinducedExponentialTwistCompact_orbit _ _ _ _ _ _ _ z f

end CompactPicture

end Langlands.Shimura.KottwitzReal
