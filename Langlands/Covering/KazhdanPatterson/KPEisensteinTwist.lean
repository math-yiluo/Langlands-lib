import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Global.PositiveRealIdeles

/-! # Unramified twists and separation of Kazhdan–Patterson characters -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.Covering.GenuineAutomorphic
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "M" => kpPowerCenterPreimage D c
local notation "Ω" => (M →* ℂˣ)
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

private theorem diagonalMatrixUnits_injective : Function.Injective (diag : (Fin r → Ideles K) → _) := by
  intro t t' h
  funext i
  apply Units.ext
  have hi := congrArg (fun x : AdelicGL K r => (x : Matrix (Fin r) (Fin r) (Adeles K)) i i) h
  simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using hi

private theorem exists_projection_diagonal (m : M) :
    ∃ t : Fin r → Ideles K, diag t = kpNumberFieldAdelicProjection D m := by
  obtain ⟨t, _, ht⟩ := m.property
  exact ⟨t, ht⟩

/-- Diagonal idele coordinates of the projected element of the power-center preimage. -/
def kpPowerCenterCoordinates : M →* (Fin r → Ideles K) where
  toFun m := (exists_projection_diagonal D c m).choose
  map_one' := by
    apply diagonalMatrixUnits_injective
    rw [(exists_projection_diagonal D c 1).choose_spec, Subgroup.coe_one, map_one, map_one]
  map_mul' x y := by
    apply diagonalMatrixUnits_injective
    rw [map_mul, (exists_projection_diagonal D c (x * y)).choose_spec,
      (exists_projection_diagonal D c x).choose_spec, (exists_projection_diagonal D c y).choose_spec,
      Subgroup.coe_mul, map_mul]

theorem kpPowerCenterCoordinates_spec (m : M) :
    diag (kpPowerCenterCoordinates D c m) = kpNumberFieldAdelicProjection D m :=
  (exists_projection_diagonal D c m).choose_spec

private def ideleNormHom : Ideles K →* ℝ :=
  NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp
    (IdeleAbsoluteValue.full K).toMonoidHom)

private theorem ideleNormHom_apply (x : Ideles K) :
    ideleNormHom x = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) :=
  rfl

private def borelHeightHom (ν : Fin r → ℂ) : (Fin r → Ideles K) →* ℂ where
  toFun := borelHeightCharacter ν
  map_one' := by
    simp [borelHeightCharacter]
  map_mul' t s := by
    change (∏ i, (ideleNormHom ((t * s) i) : ℂ) ^ ν i) =
      (∏ i, (ideleNormHom (t i) : ℂ) ^ ν i) * ∏ i, (ideleNormHom (s i) : ℂ) ^ ν i
    rw [← Finset.prod_mul_distrib]
    simp only [Pi.mul_apply, map_mul, Complex.ofReal_mul]
    exact Finset.prod_congr rfl fun i _ =>
      Complex.mul_cpow_ofReal_nonneg (IdeleAbsoluteValue.full_pos K (t i)).le
        (IdeleAbsoluteValue.full_pos K (s i)).le (ν i)

/-- The inducing character multiplied by the unramified Borel character at `ν`. -/
def kpEisensteinTwist (ν : Fin r → ℂ) (ω : Ω) : Ω :=
  ω * ((borelHeightHom ν).comp (kpPowerCenterCoordinates D c)).toHomUnits

theorem kpEisensteinTwist_apply (ν : Fin r → ℂ) (ω : Ω) (m : M) :
    (kpEisensteinTwist D c ν ω m : ℂ) = (ω m : ℂ) *
      borelHeightCharacter ν (kpPowerCenterCoordinates D c m) :=
  rfl

theorem IsKPEisensteinExponent.twist {ω : Ω} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) (ν : Fin r → ℂ) :
    IsKPEisensteinExponent D c (kpEisensteinTwist D c ν ω) (fun i => l i + (ν i).re) := by
  intro m t ht
  have hcoord : kpPowerCenterCoordinates D c m = t :=
    diagonalMatrixUnits_injective ((kpPowerCenterCoordinates_spec D c m).trans ht)
  rw [kpEisensteinTwist_apply, hcoord, norm_mul, hl m t ht, borelHeightCharacter, norm_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    have hpos := IdeleAbsoluteValue.full_pos K (t i)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_add hpos]

private theorem exists_idele_pow_norm_gt_one : ∃ a : Ideles K, 1 < ideleNormHom (a ^ n) := by
  let x : ℝ≥0ˣ := Units.mk0 2 (by norm_num)
  refine ⟨PositiveRealIdeles.full K x, ?_⟩
  rw [map_pow, ideleNormHom_apply, PositiveRealIdeles.absoluteValue_full, Units.val_pow_eq_pow_val,
    NNReal.coe_pow, ← pow_mul]
  change 1 < (2 : ℝ) ^ (Module.finrank ℚ K * n)
  exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt (Nat.mul_pos Module.finrank_pos (NeZero.pos n)))

/-- The real exponent of a character on the power-center preimage is unique. -/
theorem IsKPEisensteinExponent.unique {ω : Ω} {l l' : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) (hl' : IsKPEisensteinExponent D c ω l') : l = l' := by
  classical
  obtain ⟨a, ha⟩ := exists_idele_pow_norm_gt_one (K := K) (n := n)
  funext i
  let s : Fin r → Ideles K := Pi.mulSingle i a
  let t : Fin r → Ideles K := fun j => s j ^ n
  obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D (diag t)
  have hxM : x ∈ M := by
    change kpNumberFieldAdelicProjection D x ∈ kpPowerCenterImage K r n c
    exact ⟨t, ⟨1, ⟨1, by simp⟩, fun j => ⟨s j, by simp [t]⟩⟩, hx.symm⟩
  have hprod (e : Fin r → ℝ) :
      (∏ j, (ideleNormHom (t j)) ^ e j) = (ideleNormHom (a ^ n)) ^ e i := by
    rw [Finset.prod_eq_single i]
    · simp [t, s]
    · intro j _ hj
      simp [t, s, Pi.mulSingle_eq_of_ne hj]
    · simp
  have heq := (hl ⟨x, hxM⟩ t hx).symm.trans (hl' ⟨x, hxM⟩ t hx)
  simp only [← ideleNormHom_apply, hprod] at heq
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow (lt_trans zero_lt_one ha), Real.log_rpow (lt_trans zero_lt_one ha)] at hlog
  exact mul_right_cancel₀ (Real.log_pos ha).ne' hlog

variable (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- Pairwise distinct real parts of the twisted exponent separate the Weyl-translated
inducing characters. -/
theorem kpEisensteinWeylTwists_injective {ω : Ω} {l : Fin r → ℝ} {ν : Fin r → ℂ}
    (hl : IsKPEisensteinExponent D c ω l) (hν : Function.Injective (fun i => l i + (ν i).re)) :
    Function.Injective (fun w : Equiv.Perm (Fin r) =>
      kpEisensteinTwist D c (fun i => ν (w⁻¹ i)) (kpEisensteinWeylCharacter D c σ hσ w ω)) := by
  intro w w' hw
  have h₁ := IsKPEisensteinExponent.twist D c (IsKPEisensteinExponent.weyl D c σ hσ hl w)
    (fun i => ν (w⁻¹ i))
  have h₂ := IsKPEisensteinExponent.twist D c (IsKPEisensteinExponent.weyl D c σ hσ hl w')
    (fun i => ν (w'⁻¹ i))
  dsimp only at hw
  rw [hw] at h₁
  have heq := IsKPEisensteinExponent.unique D c h₁ h₂
  apply inv_injective
  apply Equiv.ext
  intro i
  exact hν (congrFun heq i)

end Langlands.KazhdanPatterson
