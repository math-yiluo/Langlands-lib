import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Shimura.PEL.HarrisKottwitzQuotientTest

/-! # The finite character twist for the Harris quotient test -/

noncomputable section

open Langlands.HarishChandraSchwartz Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gf" => σ.FiniteAdelicPoints
local notation "Centre" => Subgroup.center (σ.Points ℝ)

/-- The finite restriction of the adelic character used to remove the inverse
real central character. -/
def finiteScaleTwistCharacter (χ : Centre →* ℂˣ) : Gf →* ℂˣ :=
  (adelicScaleCharacter σ χ).comp (MonoidHom.inr (σ.Points ℝ) Gf)

theorem finiteScaleTwistCharacter_apply (χ : Centre →* ℂˣ) (g : Gf) :
    finiteScaleTwistCharacter σ χ g = (χ (scalarCentral σ (finiteScale σ g).val))⁻¹ := by
  have hscale : scale σ 1 = 1 := by
    simpa only [OneMemClass.coe_one, map_one] using scale_scalarPoint σ 1
  have hscalar : scalarCentral σ (finiteScale σ g).val⁻¹ =
      (scalarCentral σ (finiteScale σ g).val)⁻¹ :=
    Subtype.ext (map_inv (scalarPoint σ) (finiteScale σ g).val)
  change χ (scalarCentral σ (scale σ 1 * (finiteScale σ g).val⁻¹)) = _
  rw [hscale, one_mul, hscalar, map_inv]

theorem isLocallyConstant_finiteScaleTwistCharacter [Module.Finite ℚ A] (χ : Centre →* ℂˣ) :
    IsLocallyConstant (finiteScaleTwistCharacter σ χ) := by
  have heq : ⇑(finiteScaleTwistCharacter σ χ) =
      fun g => (χ (scalarCentral σ (finiteScale σ g).val))⁻¹ :=
    funext (finiteScaleTwistCharacter_apply σ χ)
  rw [heq]
  exact (isLocallyConstant_finiteScale σ).comp (fun r => (χ (scalarCentral σ r.val))⁻¹)

theorem isOpen_finiteScaleTwistCharacter_ker [Module.Finite ℚ A] (χ : Centre →* ℂˣ) :
    IsOpen ((finiteScaleTwistCharacter σ χ).ker : Set Gf) :=
  (isLocallyConstant_finiteScaleTwistCharacter σ χ).isOpen_fiber 1

theorem le_finiteScaleTwistCharacter_ker_of_compact
    (χ : Centre →* ℂˣ) {K : Subgroup Gf} (hK : IsCompact (K : Set Gf)) :
    K ≤ (finiteScaleTwistCharacter σ χ).ker := by
  intro g hg
  change finiteScaleTwistCharacter σ χ g = 1
  have hscalar : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  simp only [finiteScaleTwistCharacter_apply, finiteScale_eq_one_of_mem_compact σ K hK hg,
    OneMemClass.coe_one, hscalar, map_one, inv_one]

theorem isBiInvariant_finiteWeightedTest
    (χ : Centre →* ℂˣ) {K : Subgroup Gf} (hK : IsCompact (K : Set Gf))
    {φ : Gf → ℂ} (hφ : IsBiInvariant K φ) :
    IsBiInvariant K (finiteWeightedTest σ χ φ) := by
  intro k hk k' hk' g
  simp only [finiteWeightedTest, hφ k hk k' hk', map_mul,
    finiteScale_eq_one_of_mem_compact σ K hK hk,
    finiteScale_eq_one_of_mem_compact σ K hK hk', one_mul, mul_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem fixedVectors_finiteScaleTwist_eq [Module.Finite ℚ A] (χ : Centre →* ℂˣ)
    (π : Representation ℂ Gf V) {K : Subgroup Gf} (hK : IsCompact (K : Set Gf)) :
    fixedVectors (twist (finiteScaleTwistCharacter σ χ) π) K = fixedVectors π K :=
  fixedVectors_twist_eq_of_le_ker _ _ _ (le_finiteScaleTwistCharacter_ker_of_compact σ χ hK)

theorem isAdmissible_finiteScaleTwist_iff [Module.Finite ℚ A] (χ : Centre →* ℂˣ)
    (π : Representation ℂ Gf V) :
    IsAdmissible (twist (finiteScaleTwistCharacter σ χ) π) ↔ IsAdmissible π :=
  isAdmissible_twist_iff _ _ (isOpen_finiteScaleTwistCharacter_ker σ χ)

theorem isIrreducible_finiteScaleTwist_iff (χ : Centre →* ℂˣ)
    (π : Representation ℂ Gf V) :
    Representation.IsIrreducible (twist (finiteScaleTwistCharacter σ χ) π) ↔
      Representation.IsIrreducible π :=
  isIrreducible_twist_iff _ _

theorem finiteWeightedTest_smul_finiteTwistAction (χ : Centre →* ℂˣ)
    (φ : Gf → ℂ) (π : Representation ℂ Gf V) (g : Gf) (v : V) :
    finiteWeightedTest σ χ φ g • twist (finiteScaleTwistCharacter σ χ) π g v =
      φ g • π g v := by
  let z := χ (scalarCentral σ (finiteScale σ g).val)
  change ((z : ℂ) * φ g) • ((finiteScaleTwistCharacter σ χ g : ℂ) • π g v) = _
  rw [finiteScaleTwistCharacter_apply, smul_smul]
  change ((z : ℂ) * φ g * (↑(z⁻¹) : ℂ)) • π g v = _
  rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end Langlands.Shimura.KottwitzGlobal
