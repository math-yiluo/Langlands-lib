import Langlands.BaseChange.CyclicPrincipalSeriesNormalizedSimple
import Langlands.BaseChange.CyclicPrincipalSeriesRotation

/-!
# Rotation covariance of the rational simple intertwiner

Swapping the inducing parameters before evaluating the rotation gives the
same coordinate operator as applying the simple intertwiner after the
rotation for the original parameters. The coordinate formula agrees with
Waldspurger's rational specialization when `1 - q * a ≠ 0`. At
`1 - q * a = 0`, `normalizedSimple` is zero by complex inversion at zero.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Hecke
open Langlands.Conductor.UnramifiedPrincipalSeries

namespace Langlands.BaseChange.CyclicRotationIntertwiningCovariance

open CyclicPrincipalSeriesNormalizedSimple CyclicPrincipalSeriesIwahoriCoordinates
open CyclicPrincipalSeriesRotation

universe u

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))

/-- The rotation coefficient at the diagonal position `r`, for
`b` the square root of the residue cardinality. -/
def rotationWeight (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (r : Fin (m + 1)) : ℂ :=
  (b : ℂ) ^ (2 * (r.val : ℤ) - (m : ℤ)) * (z r : ℂ)

/-- Rotation as a weighted cyclic shift of inverse Weyl coordinates. -/
def rotationCoordinates (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) : Module.End ℂ (W → ℂ) where
  toFun x w := rotationWeight b z (w⁻¹ (Fin.last m)) * x (finRotate (m + 1) * w)
  map_add' x y := by
    funext w
    exact mul_add _ _ _
  map_smul' c x := by
    funext w
    change _ * (c * _) = c * (_ * _)
    rw [mul_left_comm]

theorem rotationCoordinates_apply (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (x : W → ℂ) (w : W) :
    rotationCoordinates b z x w =
      rotationWeight b z (w⁻¹ (Fin.last m)) * x (finRotate (m + 1) * w) := rfl

private theorem consecutive_weight_power (b : ℂˣ) {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    (b : ℂ) ^ (2 * (j.val : ℤ) - (m : ℤ)) =
      (b : ℂ) ^ (2 * (i.val : ℤ) - (m : ℤ)) * (b : ℂ) ^ 2 := by
  rw [show (2 * (j.val : ℤ) - (m : ℤ)) = (2 * (i.val : ℤ) - (m : ℤ)) + 2 by omega,
    zpow_add₀ b.ne_zero]
  rfl

/-- The sign-normalized simple coordinate intertwiner from `z` to `z ∘ s`
commutes with the rotation for the respective parameter tuples. -/
theorem rotationCoordinates_mul_normalizedSimple
    (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    let s := Equiv.swap i j
    let q := (b : ℂ) ^ 2
    let a : ℂ := (z i / z j : ℂˣ)
    rotationCoordinates b (z ∘ s) * normalizedSimple q a i j =
      normalizedSimple q a i j * rotationCoordinates b z := by
  let s := Equiv.swap i j
  let τ := finRotate (m + 1)
  let q := (b : ℂ) ^ 2
  let a : ℂ := (z i / z j : ℂˣ)
  change rotationCoordinates b (z ∘ s) * normalizedSimple q a i j =
    normalizedSimple q a i j * rotationCoordinates b z
  apply LinearMap.ext
  intro x
  funext w
  let r := w⁻¹ (Fin.last m)
  have hr : w r = Fin.last m := w.apply_symm_apply _
  have hss : (w * Equiv.swap i j)⁻¹ (Fin.last m) = s r := by
    change (w * s)⁻¹ (Fin.last m) = s r
    rw [mul_inv_rev, show s⁻¹ = s from Equiv.swap_inv _ _, Equiv.Perm.mul_apply]
  have hlt : i < j := by omega
  have hratio : (z i : ℂ) = a * (z j : ℂ) := by
    change (z i : ℂ) = ((z i / z j : ℂˣ) : ℂ) * (z j : ℂ)
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ (z j).ne_zero]
  have hpow : (b : ℂ) ^ (2 * (j.val : ℤ) - (m : ℤ)) =
      (b : ℂ) ^ (2 * (i.val : ℤ) - (m : ℤ)) * q :=
    consecutive_weight_power b hij
  simp only [Module.End.mul_apply, rotationCoordinates_apply, normalizedSimple_apply,
    rightSimple_apply, hss]
  rw [← mul_assoc (finRotate (m + 1)) w (Equiv.swap i j)]
  change rotationWeight b (z ∘ s) r *
      (((1 - a) * (if (τ * w) i < (τ * w) j then q * x (τ * w * s)
          else x (τ * w * s) + (q - 1) * x (τ * w)) + (q - 1) * a * x (τ * w)) /
        (1 - q * a)) =
    ((1 - a) * (if w i < w j then q * (rotationWeight b z (s r) * x (τ * w * s))
        else rotationWeight b z (s r) * x (τ * w * s) +
          (q - 1) * (rotationWeight b z r * x (τ * w))) +
      (q - 1) * a * (rotationWeight b z r * x (τ * w))) / (1 - q * a)
  by_cases hi : r = i
  · have hwi : w i = Fin.last m := hi ▸ hr
    have hwj : w j ≠ Fin.last m := fun e => hlt.ne (w.injective (hwi.trans e.symm))
    have hw : ¬ w i < w j := by rw [hwi]; exact (Fin.le_last _).not_gt
    have hτ : (τ * w) i < (τ * w) j := by
      change (finRotate (m + 1) (w i)).val < (finRotate (m + 1) (w j)).val
      rw [hwi, finRotate_last, coe_finRotate_of_ne_last hwj]
      exact Nat.zero_lt_succ _
    simp only [hi, ite_eq_left hτ, ite_eq_right hw, rotationWeight, s, Equiv.swap_apply_left,
      Function.comp_apply, hpow, hratio, div_eq_mul_inv]
    ring
  · by_cases hj : r = j
    · have hwj : w j = Fin.last m := hj ▸ hr
      have hwi : w i ≠ Fin.last m := fun e => hlt.ne (w.injective (e.trans hwj.symm))
      have hw : w i < w j := by rw [hwj]; exact lt_of_le_of_ne (Fin.le_last _) hwi
      have hτ : ¬ (τ * w) i < (τ * w) j := by
        change ¬ (finRotate (m + 1) (w i)).val < (finRotate (m + 1) (w j)).val
        rw [hwj, finRotate_last]
        exact Nat.not_lt_zero _
      simp only [hj, ite_eq_left hw, ite_eq_right hτ, rotationWeight, s, Equiv.swap_apply_right,
        Function.comp_apply, hpow, hratio, div_eq_mul_inv]
      ring
    · have hwi : w i ≠ Fin.last m := fun h => hi (w.injective (hr.trans h.symm))
      have hwj : w j ≠ Fin.last m := fun h => hj (w.injective (hr.trans h.symm))
      have hτ : (τ * w) i < (τ * w) j ↔ w i < w j := by
        change (finRotate (m + 1) (w i)).val < (finRotate (m + 1) (w j)).val ↔
          (w i).val < (w j).val
        rw [coe_finRotate_of_ne_last hwi, coe_finRotate_of_ne_last hwj, Nat.add_lt_add_iff_right]
      have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne hi hj
      simp only [hτ, hsr, rotationWeight, Function.comp_apply, div_eq_mul_inv]
      split_ifs <;> ring

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))

/-- The coordinate operator at the positive residue square root represents
the actual integrated normalized rotation test. -/
theorem rotationCoordinates_eq_test
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) (rotationUniformizer hπ))
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : W) :
    rotationCoordinates (sqrtResidueUnit hq) z (normalizedEvaluateEquiv hπ hϖ hq z f) w =
      value hϖ m (integratedAction μ (principalSeries hϖ m hq z) (principalSeries_smooth hϖ m hq z)
        (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) f.val)
        (GeneralLinear.permutation (m + 1) F w⁻¹) := by
  rw [rotationCoordinates_apply, rotationWeight, sqrtResidueUnit_val,
    value_normalizedPrincipalSeriesRotationTest hπ μ hϖ hq z]

omit [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  [μ.IsHaarMeasure] in
/-- The covariance identity for the actual residue cardinality and its
positive square root. The specialized rational intertwiner requires
`1 - q * a ≠ 0`. The formula uses the zero operator at the pole. -/
theorem rotationCoordinates_mul_normalizedSimple_residue {q : ℕ}
    (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    let s := Equiv.swap i j
    let a : ℂ := (z i / z j : ℂˣ)
    rotationCoordinates (sqrtResidueUnit hq) (z ∘ s) * normalizedSimple (q : ℂ) a i j =
      normalizedSimple (q : ℂ) a i j * rotationCoordinates (sqrtResidueUnit hq) z := by
  have hsq : (sqrtResidueUnit hq : ℂ) ^ 2 = (q : ℂ) := by
    rw [sqrtResidueUnit_val, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q),
      Complex.ofReal_natCast]
  simpa only [hsq] using rotationCoordinates_mul_normalizedSimple (sqrtResidueUnit hq) z hij

end Langlands.BaseChange.CyclicRotationIntertwiningCovariance

namespace Langlands.BaseChange

open CyclicPrincipalSeriesNormalizedSimple CyclicRotationIntertwiningCovariance

/-- The simple coordinate formula commutes with the rotation after swapping
the inducing parameters. It specializes the rational simple intertwiner
when `1 - q * a ≠ 0` and gives the zero operator at `1 - q * a = 0`. -/
def CyclicRotationIntertwiningCovarianceStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    {i j : Fin (m + 1)}, j.val = i.val + 1 →
    let s := Equiv.swap i j
    let q := (b : ℂ) ^ 2
    let a : ℂ := (z i / z j : ℂˣ)
    rotationCoordinates b (z ∘ s) * normalizedSimple q a i j =
      normalizedSimple q a i j * rotationCoordinates b z

theorem cyclicRotationIntertwiningCovariance : CyclicRotationIntertwiningCovarianceStatement :=
  fun _ b z _ _ hij => rotationCoordinates_mul_normalizedSimple b z hij

end Langlands.BaseChange
