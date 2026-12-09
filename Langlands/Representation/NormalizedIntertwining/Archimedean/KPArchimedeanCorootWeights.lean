import Langlands.Analysis.ContinuousExponentialCharacter
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Covering.KazhdanPatterson.KPEisensteinTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPComplexPolarIwasawa

/-! # The inducing weights at a positive archimedean coroot -/

noncomputable section

open Filter NumberField Set
open scoped Classical NNReal

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (borelRho)
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)

/-- The idelic norm of a single-place positive unit retains the place multiplicity. -/
theorem full_unitIdele_archimedeanPositiveUnit (x : Ioi (0 : ℝ)) :
    ((IdeleAbsoluteValue.full K (P.unitIdele (archimedeanPositiveUnit 𝕜 x)) : ℝ≥0) : ℝ) =
      (x : ℝ) ^ P.place.mult := by
  change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K P.place
    (Units.map P.ringEquiv.symm.toMonoidHom (archimedeanPositiveUnit 𝕜 x))) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion]
  change ‖P.ringEquiv.symm ((x : ℝ) : 𝕜)‖ ^ P.place.mult = _
  have h := P.norm_ringEquiv (P.ringEquiv.symm ((x : ℝ) : 𝕜))
  rw [RingEquiv.apply_symm_apply, RCLike.norm_ofReal, abs_of_pos x.property] at h
  rw [← h]

private theorem full_inv_unitIdele_archimedeanPositiveUnit (x : Ioi (0 : ℝ)) :
    ((IdeleAbsoluteValue.full K (P.unitIdele (archimedeanPositiveUnit 𝕜 x))⁻¹ : ℝ≥0) : ℝ) =
      ((x : ℝ) ^ P.place.mult)⁻¹ := by
  rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, full_unitIdele_archimedeanPositiveUnit]

variable {r : ℕ} {i j : Fin r} (hij : i ≠ j)

include hij in
private theorem log_norm_corootCoordinates (x : Ioi (0 : ℝ)) (k : Fin r) :
    Complex.log (((IdeleAbsoluteValue.full K
      (kpAdelicCorootCoordinates i j (P.unitIdele (archimedeanPositiveUnit 𝕜 x)) k) : ℝ≥0) : ℝ) : ℂ) =
      (if k = i then (P.place.mult : ℂ) * (Real.log x : ℂ) else 0) +
      (if k = j then -((P.place.mult : ℂ) * (Real.log x : ℂ)) else 0) := by
  by_cases hi : k = i
  · subst k
    simp only [kpAdelicCorootCoordinates, ite_true, ite_eq_right hij, add_zero,
      full_unitIdele_archimedeanPositiveUnit]
    rw [← Complex.ofReal_log (pow_nonneg x.property.le _), Real.log_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  · by_cases hj : k = j
    · simp only [kpAdelicCorootCoordinates, ite_eq_right hi, ite_eq_left hj, zero_add,
        full_inv_unitIdele_archimedeanPositiveUnit]
      rw [← Complex.ofReal_log (inv_nonneg.mpr (pow_nonneg x.property.le _)), Real.log_inv,
        Real.log_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast]
    · simp [kpAdelicCorootCoordinates, hi, hj]

include hij in
/-- The Borel height at a positive single-place coroot, expressed in root coordinates. -/
theorem borelHeightCharacter_unitIdele_coroot (ν : Fin r → ℂ) (x : Ioi (0 : ℝ)) :
    borelHeightCharacter ν (kpAdelicCorootCoordinates i j (P.unitIdele (archimedeanPositiveUnit 𝕜 x))) =
      ((x : ℝ) : ℂ) ^ ((P.place.mult : ℂ) * (ν i - ν j)) := by
  rw [borelHeightCharacter_eq_exp_sum,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr x.property.ne'),
    ← Complex.ofReal_log x.property.le]
  congr 1
  simp_rw [log_norm_corootCoordinates P hij, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp
  ring

variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c

/-- The diagonal idele tuple of the lifted positive coroot. -/
theorem kpPowerCenterCoordinates_kpPlacePositiveCoroot (x : Ioi (0 : ℝ)) :
    kpPowerCenterCoordinates D c (kpPlacePositiveCoroot D P c hij x) =
      kpAdelicCorootCoordinates i j (P.unitIdele (archimedeanPositiveUnit 𝕜 x)) := by
  apply diagonalMatrixUnits_injective
  rw [kpPowerCenterCoordinates_spec, kpPlacePositiveCoroot_projects]

private theorem ofReal_prod_rpow_eq_borelHeightCharacter (t : Fin r → Ideles K) :
    (↑(∏ k, ((IdeleAbsoluteValue.full K (t k) : ℝ≥0) : ℝ) ^ borelRho r k) : ℂ) =
      borelHeightCharacter (fun k => (borelRho r k : ℂ)) t := by
  rw [borelHeightCharacter, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact Complex.ofReal_cpow (IdeleAbsoluteValue.full_pos K (t k)).le _

/-- The half-modulus factor at the lifted positive coroot. -/
theorem borelHalfModulus_kpPlacePositiveCoroot (x : Ioi (0 : ℝ)) :
    (borelHalfModulus p ⟨kpPlacePositiveCoroot D P c hij x, hM (kpPlacePositiveCoroot D P c hij x).property⟩ : ℂ) =
      ((x : ℝ) : ℂ) ^ ((P.place.mult : ℂ) * ((borelRho r i : ℂ) - (borelRho r j : ℂ))) := by
  rw [borelHalfModulus_of_map_eq_diagonal _ (kpPlacePositiveCoroot_projects D P c hij x),
    ofReal_prod_rpow_eq_borelHeightCharacter, borelHeightCharacter_unitIdele_coroot P hij]

section Character

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- A continuous inducing character on the lifted positive coroot is a complex power of the
radius whenever the power-coroot lift is multiplicative. -/
theorem exists_kpPlacePositiveCoroot_character_eq_cpow
    (hA : ∀ a : A, a ^ n = 1) (ω : M →* ℂˣ)
    (hω : letI := D.adelicTopology; Continuous ω)
    (η : Ideles K →* M) (hη : ∀ a, η a = kpAdelicPowerCoroot D c hij a) :
    ∃ β : ℂ, ∀ x : Ioi (0 : ℝ), (ω (kpPlacePositiveCoroot D P c hij x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β := by
  let _ := D.adelicTopology
  change Continuous ω at hω
  let χ (x : ℝ) : ℂ := if hx : 0 < x then (ω (kpPlacePositiveCoroot D P c hij ⟨x, hx⟩) : ℂ) else 0
  have hχ : ContinuousOn χ (Ioi (0 : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x => (ω (kpPlacePositiveCoroot D P c hij x) : ℂ) :=
      Units.continuous_val.comp (hω.comp (continuous_kpPlacePositiveCoroot D P hOpen hπ hA c hij))
    convert hc using 1
    funext x
    change χ (x : ℝ) = _
    simp only [χ, dite_eq_left (show (0 : ℝ) < x.val from x.property)]
  have h1 : χ 1 = 1 := by
    simp [χ, kpPlacePositiveCoroot, ← hη, archimedeanPositiveRootUnit, archimedeanPositiveUnit]
  have hmul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : χ (x * y) = χ x * χ y := by
    simp only [χ, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_pos hx hy),
      kpPlacePositiveCoroot, ← hη]
    have hroot : archimedeanPositiveRootUnit 𝕜 n ⟨x * y, mul_pos hx hy⟩ =
        archimedeanPositiveRootUnit 𝕜 n ⟨x, hx⟩ * archimedeanPositiveRootUnit 𝕜 n ⟨y, hy⟩ := by
      apply Units.ext
      change ((((x * y) ^ ((n : ℝ)⁻¹) : ℝ) : 𝕜)) =
        ((x ^ ((n : ℝ)⁻¹) : ℝ) : 𝕜) * ((y ^ ((n : ℝ)⁻¹) : ℝ) : 𝕜)
      rw [Real.mul_rpow hx.le hy.le, RCLike.ofReal_mul]
    rw [hroot, map_mul, map_mul, map_mul, Units.val_mul]
  obtain ⟨β, hβ⟩ := Langlands.Analysis.exists_eq_cpow_of_continuous χ hχ h1 hmul
  exact ⟨β, fun x => by
    simpa only [χ, dite_eq_left (show (0 : ℝ) < x.val from x.property)] using hβ x x.property⟩

end Character

/-- The exponent of the twisted inducing weight on the positive coroot at one place. -/
def kpPlaceCorootExponent (i j : Fin r) (β : ℂ) (ν : Fin r → ℂ) : ℂ :=
  β + (P.place.mult : ℂ) * ((ν i - ν j) + ((borelRho r i : ℂ) - (borelRho r j : ℂ)))

/-- The twisted inducing character times the half modulus at the lifted positive coroot. -/
theorem kpPlacePositiveCoroot_twist_mul_halfModulus (ω : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (ω (kpPlacePositiveCoroot D P c hij x) : ℂ) = ((x : ℝ) : ℂ) ^ β)
    (ν : Fin r → ℂ) (x : Ioi (0 : ℝ)) :
    (kpEisensteinTwist D c ν ω (kpPlacePositiveCoroot D P c hij x) : ℂ) *
      (borelHalfModulus p ⟨kpPlacePositiveCoroot D P c hij x, hM (kpPlacePositiveCoroot D P c hij x).property⟩ : ℂ) =
    ((x : ℝ) : ℂ) ^ kpPlaceCorootExponent P i j β ν := by
  rw [kpEisensteinTwist_apply, kpPowerCenterCoordinates_kpPlacePositiveCoroot, hβ,
    borelHeightCharacter_unitIdele_coroot P hij, borelHalfModulus_kpPlacePositiveCoroot]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr x.property.ne'),
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr x.property.ne')]
  congr 1
  unfold kpPlaceCorootExponent
  ring

end Langlands.KazhdanPatterson
