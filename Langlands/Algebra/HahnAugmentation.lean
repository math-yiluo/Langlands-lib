import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Localization.Basic

/-!
# Augmentation and Hahn series of localized finite sums of monomials

Finite sums of real-degree monomials embed in the Hahn field. Augmentation
sends each degree monomial to one. The two maps extend across the localization
at the elements of nonzero augmentation.
-/

set_option autoImplicit false

namespace Langlands.Algebra

open HahnSeries

noncomputable section

local notation "R" => AddMonoidAlgebra ℂ ℝ
local notation "K" => HahnSeries ℝ ℂ

private def hahnMonomial : Multiplicative ℝ →* K where
  toFun d := HahnSeries.single d.toAdd 1
  map_one' := rfl
  map_mul' x y := by rw [HahnSeries.single_mul_single, mul_one]; rfl

/-- The Hahn series with the coefficients of a finite sum of monomials. -/
def monoidAlgebraToHahn : R →ₐ[ℂ] K := AddMonoidAlgebra.lift ℂ K ℝ hahnMonomial

@[simp]
theorem monoidAlgebraToHahn_single (d : ℝ) (a : ℂ) :
    monoidAlgebraToHahn (AddMonoidAlgebra.single d a) = HahnSeries.single d a := by
  rw [monoidAlgebraToHahn, AddMonoidAlgebra.lift_single]
  ext g
  by_cases hg : g = d <;> simp [hahnMonomial, hg]

@[simp]
theorem monoidAlgebraToHahn_coeff (p : R) (d : ℝ) :
    (monoidAlgebraToHahn p).coeff d = p.coeff d := by
  classical
  induction p using AddMonoidAlgebra.induction_on with
  | of g =>
    change (monoidAlgebraToHahn (AddMonoidAlgebra.single g 1)).coeff d = _
    rw [monoidAlgebraToHahn_single]
    by_cases h : d = g <;> simp [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.coeff_single, h]
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | smul a p hp =>
    simp only [map_smul, HahnSeries.coeff_smul, hp, AddMonoidAlgebra.coeff_smul_apply]

theorem monoidAlgebraToHahn_injective : Function.Injective monoidAlgebraToHahn := by
  intro p q hpq
  ext d
  simpa only [monoidAlgebraToHahn_coeff] using congrArg (fun x : K => x.coeff d) hpq

/-- Augmentation sends every degree monomial to one. -/
def realMonoidAlgebraAugmentation : R →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℝ (1 : Multiplicative ℝ →* ℂ)

@[simp]
theorem realMonoidAlgebraAugmentation_single (d : ℝ) (a : ℂ) :
    realMonoidAlgebraAugmentation (AddMonoidAlgebra.single d a) = a := by
  simp [realMonoidAlgebraAugmentation]

/-- The multiplicative set on which augmentation takes nonzero values. -/
def augmentationDenominators : Submonoid R :=
  (IsUnit.submonoid ℂ).comap realMonoidAlgebraAugmentation.toMonoidHom

/-- The localization of the finite monomial algebra at nonzero augmentation. -/
abbrev AugmentationLocalization := Localization augmentationDenominators

local notation "S" => AugmentationLocalization

private theorem hahn_units (y : augmentationDenominators) : IsUnit (monoidAlgebraToHahn y.1) := by
  apply isUnit_iff_ne_zero.mpr
  intro hy
  have hy₀ : y.1 = 0 := monoidAlgebraToHahn_injective (hy.trans (map_zero _).symm)
  have hau : IsUnit (realMonoidAlgebraAugmentation y.1) := y.2
  exact hau.ne_zero (by simp [hy₀])

/-- The Hahn evaluation on the augmentation localization. -/
def augmentationLocalizationToHahn : S →ₐ[ℂ] K := IsLocalization.liftAlgHom hahn_units

/-- The augmentation extends by division across the localization. -/
def localizedAugmentation : S →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (f := realMonoidAlgebraAugmentation)
    (fun y : augmentationDenominators => y.2)

theorem augmentationLocalizationToHahn_injective : Function.Injective augmentationLocalizationToHahn := by
  change Function.Injective (IsLocalization.lift hahn_units : S →+* K)
  apply (IsLocalization.lift_injective_iff hahn_units).2
  intro p q
  refine ⟨?_, fun hpq => congrArg (algebraMap R S) (monoidAlgebraToHahn_injective hpq)⟩
  intro hpq
  simpa only [IsLocalization.lift_eq] using congrArg (IsLocalization.lift hahn_units : S →+* K) hpq

/-- A degree monomial with a scalar coefficient, viewed in the localization. -/
def localizedMonomial (d : ℝ) (a : ℂ) : S := algebraMap R S (AddMonoidAlgebra.single d a)

@[simp]
theorem localizedMonomial_zero (a : ℂ) : localizedMonomial 0 a = algebraMap ℂ S a := rfl

@[simp]
theorem augmentationLocalizationToHahn_monomial (d : ℝ) (a : ℂ) :
    augmentationLocalizationToHahn (localizedMonomial d a) = HahnSeries.single d a := by
  change IsLocalization.lift hahn_units (algebraMap R S (AddMonoidAlgebra.single d a)) = _
  simp

@[simp]
theorem localizedAugmentation_monomial (d : ℝ) (a : ℂ) :
    localizedAugmentation (localizedMonomial d a) = a := by
  change IsLocalization.lift (fun y : augmentationDenominators =>
    (show IsUnit (realMonoidAlgebraAugmentation y.1) from y.2))
    (algebraMap R S (AddMonoidAlgebra.single d a)) = _
  simp

private theorem one_sub_single_mem_augmentationDenominators (d : ℝ) (a : ℂ) (ha : a ≠ 1) :
    1 - AddMonoidAlgebra.single d a ∈ augmentationDenominators := by
  change IsUnit (realMonoidAlgebraAugmentation (1 - AddMonoidAlgebra.single d a))
  simpa only [map_sub, map_one, realMonoidAlgebraAugmentation_single] using
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha.symm)

/-- The inverse of one minus a monomial of augmentation different from one. -/
def localizedGeometricSum (d : ℝ) (a : ℂ) (ha : a ≠ 1) : S :=
  IsLocalization.mk' S 1 ⟨1 - AddMonoidAlgebra.single d a,
    one_sub_single_mem_augmentationDenominators d a ha⟩

theorem one_sub_localizedMonomial_mul_localizedGeometricSum (d : ℝ) (a : ℂ) (ha : a ≠ 1) :
    (1 - localizedMonomial d a) * localizedGeometricSum d a ha = 1 := by
  simpa only [map_sub, map_one, localizedMonomial, localizedGeometricSum] using
    IsLocalization.mk'_spec'_mk S (1 : R) _ (one_sub_single_mem_augmentationDenominators d a ha)

@[simp]
theorem localizedAugmentation_geometricSum (d : ℝ) (a : ℂ) (ha : a ≠ 1) :
    localizedAugmentation (localizedGeometricSum d a ha) = (1 - a)⁻¹ := by
  have h := congrArg localizedAugmentation
    (one_sub_localizedMonomial_mul_localizedGeometricSum d a ha)
  simp only [map_mul, map_one, map_sub, localizedAugmentation_monomial] at h
  exact eq_inv_of_mul_eq_one_right h

@[simp]
theorem augmentationLocalizationToHahn_geometricSum {d : ℝ} (hd : 0 < d) (a : ℂ) (ha : a ≠ 1) :
    augmentationLocalizationToHahn (localizedGeometricSum d a ha) =
      (SummableFamily.powers (HahnSeries.single d a)).hsum := by
  have h := congrArg augmentationLocalizationToHahn
    (one_sub_localizedMonomial_mul_localizedGeometricSum d a ha)
  simp only [map_mul, map_one, map_sub, augmentationLocalizationToHahn_monomial] at h
  have hpos : 0 < (HahnSeries.single d a).orderTop :=
    (show (0 : WithTop ℝ) < (d : WithTop ℝ) by exact_mod_cast hd).trans_le orderTop_single_le
  exact left_inv_eq_right_inv ((mul_comm _ _).trans h)
    (SummableFamily.one_sub_self_mul_hsum_powers hpos)

end

end Langlands.Algebra
