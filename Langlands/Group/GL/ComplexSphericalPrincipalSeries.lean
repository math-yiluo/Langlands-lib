import Langlands.Group.GL.ComplexSphericalRootProduct
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries

/-! # The complex spherical integral on the normalized unramified principal series -/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.GeneralLinear.ComplexSpherical

open Iwasawa
open Langlands.Conductor.UnramifiedPrincipalSeries
open PositiveSpherical (residueUnit isUniformizingElement_of_ord_eq_one)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {π : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) π)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)

/-- The inducing Borel character restricted to the torus of uniformizer powers. -/
def principalSeriesExponentCharacter : ExponentCharacter m :=
  (normalizedCharacter hϖ m hq z).comp
    { toFun := fun lam => torusBorel m π (Multiplicative.toAdd lam)
      map_one' := Subtype.ext (PositiveSpherical.torus_zero (π := π))
      map_mul' := fun a b => Subtype.ext
        (PositiveSpherical.torus_add (π := π) (Multiplicative.toAdd a) (Multiplicative.toAdd b)) }

theorem principalSeriesExponentCharacter_apply (lam : Fin (m + 1) → ℤ) :
    principalSeriesExponentCharacter hϖ hq z (Multiplicative.ofAdd lam) =
      sqrtResidueUnit hq ^ (-∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * lam i) *
        ∏ i, z i ^ lam i := by
  change normalizedCharacter hϖ m hq z (torusBorel m π lam) = _
  simp [normalizedCharacter, halfModulusCharacter, modulusExponent, zpowersHom] <;>
    simp only [mul_comm]

/-- The actual smooth spherical section evaluates to the complex Iwasawa spherical function. -/
theorem sphericalSection_eq_spherical (hπ : FML.ord F (π : F) = 1) (g : GeneralLinear (m + 1) F) :
    value hϖ m (sphericalSection hϖ m hq z) g =
      spherical hπ (principalSeriesExponentCharacter hϖ hq z) g := by
  let φ := value hϖ m (sphericalSection hϖ m hq z)
  have hU (u : GeneralLinear (m + 1) F) (hu : u ∈ upperUnipotent (m + 1) F)
      (g : GeneralLinear (m + 1) F) : φ (u * g) = φ g := by
    let b : Borel (F := F) m := ⟨u, hu.1⟩
    have hdiag (i : Fin (m + 1)) : diagonalUnit m i b = 1 := Units.ext (hu.2 i)
    change sphericalValue hϖ m hq z (b.val * g) = sphericalValue hϖ m hq z g
    rw [sphericalValue_covariance, normalizedCharacter_apply]
    simp [halfModulusCharacter_apply, hdiag]
  have hT (lam : Fin (m + 1) → ℤ) (g : GeneralLinear (m + 1) F) :
      φ (torus π lam * g) =
        (principalSeriesExponentCharacter hϖ hq z (Multiplicative.ofAdd lam) : ℂ) * φ g := by
    change sphericalValue hϖ m hq z ((torusBorel m π lam).val * g) = _
    rw [sphericalValue_covariance]
    rfl
  have h := eq_mul_spherical hπ hU
    (fun g _ hk => sphericalSection_mul_integral hϖ m hq z g hk) hT g
  simpa only [φ, sphericalSection_one, one_mul] using h

private theorem residueUnit_eq_sqrt_sq :
    positiveUnitsToComplex (residueUnit F) = sqrtResidueUnit hq ^ 2 := by
  apply Units.ext
  rw [coe_positiveUnitsToComplex, Units.val_pow_eq_pow_val, sqrtResidueUnit_val,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp only [PositiveSpherical.residueUnit_val, NNReal.coe_natCast]
  rw [hq]
  rfl

/-- The root values of the normalized section are ratios of its Satake parameters. -/
theorem rootValue_principalSeriesExponentCharacter (i j : Fin (m + 1)) :
    rootValue F (principalSeriesExponentCharacter hϖ hq z) i j = z i / z j := by
  let a (l : Fin (m + 1)) : ℤ := (m : ℤ) - 2 * (l : ℤ)
  have hsum (k : Fin (m + 1)) :
      (∑ l, a l * (Pi.single k 1 : Fin (m + 1) → ℤ) l) = a k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have hprod (k : Fin (m + 1)) : (∏ l, z l ^ (Pi.single k 1 : Fin (m + 1) → ℤ) l) = z k := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have hweight : -(∑ l, a l * (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) l) =
      -(2 * ((j.val : ℤ) - (i.val : ℤ))) := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, a]
    ring
  have hind :
      (∏ l, z l ^ (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) l) = z i / z j := by
    simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      hprod, div_eq_mul_inv]
  have hqpow :
      positiveUnitsToComplex (residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ))) =
        sqrtResidueUnit hq ^ (2 * ((j.val : ℤ) - (i.val : ℤ))) := by
    rw [map_zpow, residueUnit_eq_sqrt_sq hq, ← zpow_natCast, ← _root_.zpow_mul]
    rfl
  rw [rootValue, principalSeriesExponentCharacter_apply, hind, hqpow]
  change (sqrtResidueUnit hq ^ (-(∑ l, a l * _)) * (z i / z j)) * _ = _
  rw [hweight, zpow_neg, mul_right_comm, inv_mul_cancel, one_mul]

variable [MeasurableSpace F] [BorelSpace F]

/-- At the identity the standard intertwining integral of the normalized spherical
section is the product of the root factors on the inverted Satake ratios. -/
theorem intertwining_sphericalSection_at_one (hπ : FML.ord F (π : F) = 1)
    (μF : Measure F) [μF.IsAddHaarMeasure] (w : Equiv.Perm (Fin (m + 1)))
    (hz : ∀ i j : Fin (m + 1), i < j → w j < w i → ‖((z i / z j : ℂˣ) : ℂ)‖ < 1) :
    intertwining μF w (value hϖ m (sphericalSection hϖ m hq z)) 1 =
      ∏ p ∈ permutationInversions (m + 1) w,
        (μF.real ((ValuativeRel.valuation F).integer : Set F) : ℂ) *
          gindikinKarpelevichFactor F ((z p.1 / z p.2 : ℂˣ) : ℂ) := by
  let χ := principalSeriesExponentCharacter hϖ hq z
  have hχ : PositiveSpherical.RootCondition F w (normCharacter χ) := by
    intro i j hij hwij
    have h := hz i j hij hwij
    rw [← rootValue_principalSeriesExponentCharacter hϖ hq z, norm_rootValue] at h
    exact Units.val_lt_val.mp (NNReal.coe_lt_coe.mp h)
  rw [show value hϖ m (sphericalSection hϖ m hq z) = spherical hπ χ from
      funext (sphericalSection_eq_spherical hϖ hq z hπ),
    intertwining_spherical_product hπ μF w hχ, spherical_one, mul_one]
  simp only [sphericalIntertwiningScalar, χ, rootValue_principalSeriesExponentCharacter]

end Langlands.GeneralLinear.ComplexSpherical
