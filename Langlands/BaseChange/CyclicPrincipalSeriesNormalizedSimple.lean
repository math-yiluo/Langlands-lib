import Langlands.BaseChange.CyclicPrincipalSeriesSign
import Langlands.BaseChange.CyclicPrincipalSeriesSimpleIntertwining

/-!
# A sign-normalized simple intertwiner in Weyl coordinates

The standard integral in the convergence chamber identifies the rational
coordinate operator with the simple intertwiner normalized to act by `-1`
on the finite sign line.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

namespace Langlands.BaseChange.CyclicPrincipalSeriesNormalizedSimple

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesSign
open CyclicPrincipalSeriesSimpleIntertwining

universe u

variable {n : ℕ}

local notation "W" => Equiv.Perm (Fin n)

/-- The right simple Hecke operator on inverse Weyl coordinates. It is the
finite left simple formula transported by inversion of the Weyl argument. -/
def rightSimple (q : ℂ) (i j : Fin n) : Module.End ℂ (W → ℂ) where
  toFun x w := if w i < w j then q * x (w * Equiv.swap i j)
    else x (w * Equiv.swap i j) + (q - 1) * x w
  map_add' x y := by
    funext w
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem rightSimple_apply (q : ℂ) (i j : Fin n) (x : W → ℂ) (w : W) :
    rightSimple q i j x w = if w i < w j then q * x (w * Equiv.swap i j)
      else x (w * Equiv.swap i j) + (q - 1) * x w := rfl

/-- The right simple quadratic relation, evaluated on a coordinate vector. -/
theorem rightSimple_apply_apply (q : ℂ) {i j : Fin n} (hij : i ≠ j) (x : W → ℂ) :
    rightSimple q i j (rightSimple q i j x) = (q - 1) • rightSimple q i j x + q • x := by
  funext w
  have hss : w * Equiv.swap i j * Equiv.swap i j = w := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  obtain hw | hw := lt_or_gt_of_ne (w.injective.ne hij)
  · have hs : ¬ (w * Equiv.swap i j) i < (w * Equiv.swap i j) j := by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using hw.not_gt
    simp only [rightSimple_apply, ite_eq_left hw, ite_eq_right hs, hss,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hs : (w * Equiv.swap i j) i < (w * Equiv.swap i j) j := by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hw
    simp only [rightSimple_apply, ite_eq_right hw.not_gt, ite_eq_left hs, hss,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem rightSimple_signCoordinates (q : ℂ) (hq : q ≠ 0) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    rightSimple q i j (signCoordinates q) = -signCoordinates q := by
  funext w
  have hlt : i < j := by omega
  have hdesc (v : W) (hv : v j < v i) :
      signCoordinates q (v * Equiv.swap i j) = -q * signCoordinates q v := by
    unfold signCoordinates
    rw [← permutationInversionCount_mul_simpleReflection hij.symm hv, pow_succ]
    change _ = -q * ((-q)⁻¹ ^ permutationInversionCount n (v * Equiv.swap i j) * (-q)⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hq), mul_one]
  rw [rightSimple_apply, Pi.neg_apply]
  obtain hw | hw := lt_or_gt_of_ne (w.injective.ne hlt.ne)
  · have hs : (w * Equiv.swap i j) j < (w * Equiv.swap i j) i := by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hw
    have h := hdesc (w * Equiv.swap i j) hs
    rw [mul_assoc, Equiv.swap_mul_self, mul_one, neg_mul] at h
    rw [ite_eq_left hw, h, neg_neg]
  · rw [ite_eq_right hw.not_gt, hdesc w hw]
    ring

/-- The rational simple intertwiner for source ratio `a=z i/z j`.
It is regular where `1-q*a` is nonzero. -/
def normalizedSimple (q a : ℂ) (i j : Fin n) : Module.End ℂ (W → ℂ) :=
  (1 - q * a)⁻¹ • ((1 - a) • rightSimple q i j + ((q - 1) * a) • 1)

theorem normalizedSimple_apply (q a : ℂ) (i j : Fin n) (x : W → ℂ) (w : W) :
    normalizedSimple q a i j x w =
      ((1 - a) * rightSimple q i j x w + (q - 1) * a * x w) / (1 - q * a) := by
  simp only [normalizedSimple, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]

/-- Waldspurger's formula uses the parameter ratio in the target series. -/
theorem normalizedSimple_apply_targetRatio (q a : ℂ) (ha : a ≠ 0) (h : 1 - q * a ≠ 0)
    (i j : Fin n) (x : W → ℂ) (w : W) :
    normalizedSimple q a i j x w =
      ((a⁻¹ - 1) * rightSimple q i j x w + (q - 1) * x w) / (a⁻¹ - q) := by
  have ht : a⁻¹ - q ≠ 0 := by
    intro he
    apply h
    calc
      1 - q * a = (a⁻¹ - q) * a := by rw [sub_mul, inv_mul_cancel₀ ha]
      _ = 0 := by rw [he, zero_mul]
  rw [normalizedSimple_apply]
  field_simp [ha, h, ht]

theorem normalizedSimple_signCoordinates (q a : ℂ) (hq : q ≠ 0) (ha : 1 - q * a ≠ 0)
    {i j : Fin n} (hij : j.val = i.val + 1) :
    normalizedSimple q a i j (signCoordinates q) = -signCoordinates q := by
  funext w
  rw [normalizedSimple_apply, rightSimple_signCoordinates q hq hij, Pi.neg_apply]
  apply (div_eq_iff ha).2
  ring

private theorem normalizedSimple_eq_scale (q a : ℂ) (hq : q ≠ 0)
    (ha : 1 - a ≠ 0) (hden : 1 - q * a ≠ 0) (i j : Fin n) (x : W → ℂ) (w : W) :
    normalizedSimple q a i j x w = (q * (1 - a) / (1 - q * a)) *
      (((1 - q⁻¹ * a) / (1 - a)) * x w +
        (if w i < w j then 1 else q⁻¹) * (x (w * Equiv.swap i j) - x w)) := by
  rw [normalizedSimple_apply, rightSimple_apply]
  apply (div_eq_iff hden).2
  rw [mul_right_comm (q * (1 - a) / (1 - q * a)), div_mul_cancel₀ _ hden]
  by_cases hw : w i < w j
  · simp only [ite_eq_left hw]
    field_simp [hq, ha]
    ring
  · simp only [ite_eq_right hw]
    field_simp [hq, ha]
    ring

/-- At the Steinberg wall the rational operator is the negative of the simple
sign projection. -/
theorem normalizedSimple_at_wall (q : ℂ) (hq : q ≠ 1) (hq' : q + 1 ≠ 0) (i j : Fin n) :
    normalizedSimple q q i j = (q + 1)⁻¹ • (rightSimple q i j - q • 1) := by
  have hden : 1 - q * q ≠ 0 := by
    rw [show 1 - q * q = (1 - q) * (q + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hq.symm) hq'
  apply LinearMap.ext
  intro x
  funext w
  simp only [normalizedSimple_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [inv_mul_eq_div, div_eq_div_iff hden hq']
  ring

/-- At source ratio `q`, the image consists of the simple right sign vectors. -/
theorem mem_range_normalizedSimple_at_wall (q : ℂ) (hq : q ≠ 1) (hq' : q + 1 ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (y : W → ℂ) :
    y ∈ LinearMap.range (normalizedSimple q q i j) ↔ rightSimple q i j y = -y := by
  rw [normalizedSimple_at_wall q hq hq' i j]
  constructor
  · rintro ⟨x, rfl⟩
    change rightSimple q i j ((q + 1)⁻¹ • (rightSimple q i j x - q • x)) =
      -((q + 1)⁻¹ • (rightSimple q i j x - q • x))
    rw [map_smul, map_sub, map_smul, rightSimple_apply_apply q hij]
    funext w
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · intro hy
    refine ⟨-y, ?_⟩
    change (q + 1)⁻¹ • (rightSimple q i j (-y) - q • (-y)) = y
    rw [map_neg, hy, neg_neg]
    funext w
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    calc
      _ = ((q + 1)⁻¹ * (q + 1)) * y w := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq', one_mul]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)

local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))

/-- The rational operator agrees with the scaled actual simple integral in the
convergence chamber, for additive Haar measure giving the integers mass one. -/
theorem normalizedSimple_eq_intertwining {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
    (hμ : μ.real ((valuation F).integer : Set F) = 1)
    (hz : ‖((z i / z j : ℂˣ) : ℂ)‖ < 1)
    (ha : 1 - (q : ℂ) * ((z i / z j : ℂˣ) : ℂ) ≠ 0)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : Equiv.Perm (Fin (m + 1))) :
    let a : ℂ := (z i / z j : ℂˣ)
    let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
    normalizedSimple (q : ℂ) a i j x w =
      ((q : ℂ) * (1 - a) / (1 - (q : ℂ) * a)) *
        ComplexSpherical.intertwining μ (Equiv.swap i j) (value hϖ m f.val)
          (GeneralLinear.permutation (m + 1) F w⁻¹) := by
  let a : ℂ := (z i / z j : ℂˣ)
  have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (residueCardinality_pos hq).ne'
  have ha₁ : 1 - a ≠ 0 := by
    intro h
    have he : a = 1 := (sub_eq_zero.mp h).symm
    change ‖a‖ < 1 at hz
    rw [he, norm_one] at hz
    exact lt_irrefl _ hz
  rw [simpleIntertwining hπ hϖ hq z hij hord μ hz f w]
  simp only [hμ, Complex.ofReal_one, one_mul]
  exact normalizedSimple_eq_scale (q : ℂ) a hq₀ ha₁ ha i j _ w

end Langlands.BaseChange.CyclicPrincipalSeriesNormalizedSimple

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesNormalizedSimple

universe u

/-- The sign-normalized rational simple operator agrees with the scaled
standard integral on the chamber where the integral converges and the
normalizing denominator is nonzero. -/
def CyclicPrincipalSeriesNormalizedSimpleStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ),
    FML.ord F (ϖ : F) = 1 →
    ∀ {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
      {i j : Fin (m + 1)}, j.val = i.val + 1 →
    ∀ (μ : Measure F) [μ.IsAddHaarMeasure],
    μ.real ((valuation F).integer : Set F) = 1 →
    ‖((z i / z j : ℂˣ) : ℂ)‖ < 1 →
    1 - (q : ℂ) * ((z i / z j : ℂˣ) : ℂ) ≠ 0 →
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    ∀ (f : fixedVectors (principalSeries hϖ m hq z) I.toSubgroup) (w : Equiv.Perm (Fin (m + 1))),
    let a : ℂ := (z i / z j : ℂˣ)
    let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
    normalizedSimple (q : ℂ) a i j x w =
      ((q : ℂ) * (1 - a) / (1 - (q : ℂ) * a)) *
        ComplexSpherical.intertwining μ (Equiv.swap i j) (value hϖ m f.val)
          (GeneralLinear.permutation (m + 1) F w⁻¹)

theorem cyclicPrincipalSeriesNormalizedSimple : CyclicPrincipalSeriesNormalizedSimpleStatement :=
  fun _ _ _ _ _ _ _ _ _ hπ _ hϖ hord _ hq z _ _ hij μ _ hμ hz ha f w =>
    normalizedSimple_eq_intertwining hπ hϖ hq z hij hord μ hμ hz ha f w

end Langlands.BaseChange
