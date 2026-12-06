import Langlands.Shimura.PEL.HarrisKottwitzNormOneAction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzProductAction

/-! # The adelic action with the inverse split central character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gℝ" => σ.Points ℝ
local notation "G₁" => (normOne σ)
local notation "Gf" => σ.FiniteAdelicPoints
local notation "H" => QuotientPoints σ

private def realScaleCharacter (χ : Subgroup.center Gℝ →* ℂˣ) : Gℝ →* ℂˣ where
  toFun g := χ (scalarCentral σ (scale σ g))
  map_one' := by
    have h : scale σ (1 : Gℝ) = 1 := scale_normOne σ (1 : G₁)
    rw [h, show scalarCentral σ 1 = 1 from Subtype.ext (map_one (scalarPoint σ)), map_one]
  map_mul' g h := by
    rw [scale_mul]
    exact (congrArg χ (Subtype.ext (map_mul (scalarPoint σ) (scale σ g) (scale σ h)))).trans
      (map_mul χ _ _)

/-- The inverse real central character evaluated at the real scale divided by the finite
scale. The ratio is one on diagonal rational points. -/
def inverseAdelicScaleCharacter (χ : Subgroup.center Gℝ →* ℂˣ) : Gℝ × Gf →* ℂˣ :=
  ((realScaleCharacter σ χ)⁻¹.comp (MonoidHom.fst Gℝ Gf)) *
    ((finiteScaleCharacter σ χ).comp (MonoidHom.snd Gℝ Gf))

theorem inverseAdelicScaleCharacter_apply (χ : Subgroup.center Gℝ →* ℂˣ) (a : Gℝ) (g : Gf) :
    inverseAdelicScaleCharacter σ χ (a, g) =
      (χ (scalarCentral σ (scale σ a)))⁻¹ * finiteScaleCharacter σ χ g := rfl

@[simp] theorem inverseAdelicScaleCharacter_apply_finite (χ : Subgroup.center Gℝ →* ℂˣ) (g : Gf) :
    inverseAdelicScaleCharacter σ χ (1, g) = finiteScaleCharacter σ χ g := by
  change ((realScaleCharacter σ χ) 1)⁻¹ * finiteScaleCharacter σ χ g = _
  rw [map_one, inv_one, one_mul]

@[simp] theorem inverseAdelicScaleCharacter_apply_real (χ : Subgroup.center Gℝ →* ℂˣ) (a : Gℝ) :
    inverseAdelicScaleCharacter σ χ (a, 1) = (χ (scalarCentral σ (scale σ a)))⁻¹ := by
  rw [inverseAdelicScaleCharacter_apply, map_one, mul_one]

theorem inverseAdelicScaleCharacter_diagonal [Module.Finite ℚ A]
    (χ : Subgroup.center Gℝ →* ℂˣ) (γ : σ.similitudes) :
    inverseAdelicScaleCharacter σ χ (σ.diagonalPoints ℝ γ, σ.finiteAdelicDiagonal γ) = 1 := by
  change (χ (scalarCentral σ (scale σ (σ.diagonalPoints ℝ γ))))⁻¹ *
    χ (scalarCentral σ (finiteScale σ (σ.finiteAdelicDiagonal γ)).val) = 1
  rw [finiteScale_diagonal, inv_mul_cancel]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "End" => (V →L[ℂ] V)

/-- Extend the quotient action to the adelic product with inverse character on the
positive split centre and the corresponding twist of its finite factor. -/
def adelicActionOfQuotient (χ : Subgroup.center Gℝ →* ℂˣ) (π : H →* End) :
    Gℝ × Gf →* End :=
  let p : Gℝ × Gf →* H :=
    ((normalizedHom σ).comp (MonoidHom.fst Gℝ Gf)).prod (MonoidHom.snd Gℝ Gf)
  { toFun g := (inverseAdelicScaleCharacter σ χ g : ℂ) • π (p g)
    map_one' := by simp
    map_mul' g h := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm] }

theorem adelicActionOfQuotient_apply (χ : Subgroup.center Gℝ →* ℂˣ) (π : H →* End)
    (a : Gℝ) (g : Gf) :
    adelicActionOfQuotient σ χ π (a, g) =
      (inverseAdelicScaleCharacter σ χ (a, g) : ℂ) • π ((normalized σ a, g) : H) := rfl

@[simp] theorem adelicActionOfQuotient_finite (χ : Subgroup.center Gℝ →* ℂˣ)
    (π : H →* End) (g : Gf) :
    adelicActionOfQuotient σ χ π (1, g) = (finiteScaleCharacter σ χ g : ℂ) • π ((1, g) : H) := by
  rw [adelicActionOfQuotient_apply, inverseAdelicScaleCharacter_apply_finite]
  have h : normalized σ (1 : Gℝ) = 1 := (normalizedHom σ).map_one
  rw [h]

theorem adelicActionOfQuotient_real (χ : Subgroup.center Gℝ →* ℂˣ)
    (π : H →* End) (a : Gℝ) :
    adelicActionOfQuotient σ χ π (a, 1) =
      extendNormOneAction σ χ⁻¹ (π.comp (MonoidHom.inl G₁ Gf)) a := by
  rw [adelicActionOfQuotient_apply, inverseAdelicScaleCharacter_apply_real, extendNormOneAction_apply]
  rfl

theorem adelicActionOfQuotient_diagonal [Module.Finite ℚ A] (χ : Subgroup.center Gℝ →* ℂˣ)
    (π : H →* End) (γ : σ.similitudes) :
    adelicActionOfQuotient σ χ π (σ.diagonalPoints ℝ γ, σ.finiteAdelicDiagonal γ) =
      π (rationalPoint σ γ) := by
  rw [adelicActionOfQuotient_apply, inverseAdelicScaleCharacter_diagonal, Units.val_one, one_smul]
  rfl

theorem adelicActionOfQuotient_finite_of_mem_compact (χ : Subgroup.center Gℝ →* ℂˣ)
    (π : H →* End) {J : Subgroup Gf} (hJ : IsCompact (J : Set Gf)) {g : Gf} (hg : g ∈ J) :
    adelicActionOfQuotient σ χ π (1, g) = π ((1, g) : H) := by
  rw [adelicActionOfQuotient_finite, finiteScaleCharacter_eq_one_of_mem_compact σ χ J hJ hg,
    Units.val_one, one_smul]

/-- In the extended action, the usual finite coset sum already includes the scale twist
from the product-coordinate test. -/
theorem finiteScaleTwistedHeckeSum_eq_adelicAction (χ : Subgroup.center Gℝ →* ℂˣ)
    (π : H →* End) {J : Subgroup Gf} {R : Type*} [CommRing R] (emb : R →+* ℂ)
    (w : Gf ⧸ J →₀ R) (x : V) :
    finiteScaleTwistedHeckeSum σ (π.comp (MonoidHom.inr G₁ Gf)) χ emb w x =
      w.sum (fun q c => emb c • adelicActionOfQuotient σ χ π (1, q.out) x) := by
  rw [finiteScaleTwistedHeckeSum_apply]
  simp only [adelicActionOfQuotient_finite, smul_apply, smul_smul, mul_comm]
  rfl

end Langlands.Shimura.KottwitzGlobal
