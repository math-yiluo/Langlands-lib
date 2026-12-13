import Langlands.Covering.KazhdanPatterson.KPTracePowerDescent
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # Removing the central scalar before descending regular elliptic powers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter determinant)
open BaseChange JacquetLanglands NumberField IsDedekindDomain Filter

variable {F : Type*} [Field F] {r n : ℕ} (c : ℤ)

/-- The determinant correction removing the central factor modulo `n`-th powers. -/
def traceDeterminantScalar (g : GeneralLinear r F) : Fˣ := determinant g ^ (2 * c + 1)

/-- A scalar allowed by the cover center criterion is recovered modulo powers from
any decomposition as the scalar times an `n`-th power. -/
theorem traceDeterminantScalar_of_scalar_mul_pow {a b : Fˣ}
    (hb : b ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c)) (x : GeneralLinear r F) :
    traceDeterminantScalar c (scalar a * x ^ n) = a * (b * traceDeterminantScalar c x) ^ n := by
  have ha : (a ^ r) ^ (2 * c + 1) = a * b ^ n := by
    rw [hb, ← zpow_natCast a r, ← zpow_mul]
    conv_rhs => lhs; rw [← zpow_one a]
    rw [← zpow_add]
    congr 1
    ring
  have hd : determinant (scalar a : GeneralLinear r F) = a ^ r := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  unfold traceDeterminantScalar
  rw [map_mul, hd, map_pow, mul_zpow, ha, mul_pow, mul_assoc,
    ← zpow_natCast (determinant x) n, ← zpow_mul, zpow_mul', zpow_natCast]

/-- The determinant correction reduces a central multiple of a power to a power. -/
theorem exists_pow_eq_traceDeterminantScalar_inv_mul (g : GeneralLinear r F)
    {a b : Fˣ} (hb : b ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c))
    {x : GeneralLinear r F} (hg : g = scalar a * x ^ n) :
    ∃ y : GeneralLinear r F, y ^ n = scalar (traceDeterminantScalar c g)⁻¹ * g := by
  let d := b * traceDeterminantScalar c x
  have hd : traceDeterminantScalar c g = a * d ^ n := by
    rw [hg]; exact traceDeterminantScalar_of_scalar_mul_pow c hb x
  refine ⟨scalar d⁻¹ * x, ?_⟩
  have hc : Commute (scalar d⁻¹) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [hc.mul_pow, ← map_pow, inv_pow, hd, hg, ← mul_assoc, ← map_mul, mul_inv_rev,
    mul_assoc (d ^ n)⁻¹, inv_mul_cancel, mul_one]

/-- If the correction leaves a power then the correcting scalar itself meets the
scalar power condition for the center. -/
theorem traceDeterminantScalar_center_condition (g : GeneralLinear r F)
    {x : GeneralLinear r F} (hx : x ^ n = scalar (traceDeterminantScalar c g)⁻¹ * g) :
    ∃ b : Fˣ, b ^ n = traceDeterminantScalar c g ^ ((r : ℤ) - 1 + 2 * r * c) := by
  have hd : determinant (scalar (traceDeterminantScalar c g)⁻¹ : GeneralLinear r F) =
      (traceDeterminantScalar c g)⁻¹ ^ r := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have he : (determinant x)⁻¹ ^ n = determinant g ^ ((r : ℤ) - 1 + 2 * r * c) := by
    rw [inv_pow, ← map_pow, hx, map_mul, hd, inv_pow, mul_inv_rev, inv_inv]
    unfold traceDeterminantScalar
    rw [← zpow_natCast _ r, ← zpow_mul, ← zpow_neg_one, ← zpow_add]
    congr 1
    ring
  refine ⟨(determinant x)⁻¹ ^ (2 * c + 1), ?_⟩
  rw [← zpow_natCast _ n, ← zpow_mul, zpow_mul', zpow_natCast, he]
  unfold traceDeterminantScalar
  rw [← zpow_mul, zpow_mul']

variable {K : Type*} [Field K] [NumberField K]

/-- Descent of regular elliptic central multiples of powers, with the same
scalar power criterion as in the local center calculation. -/
theorem exists_central_mul_pow_of_eventually [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (g : GeneralLinear r K) (hg : IsRegularElliptic g)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ (a b : (v.adicCompletion K)ˣ) (x : GeneralLinear r (v.adicCompletion K)),
        b ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c) ∧
          baseChange K (v.adicCompletion K) r g = scalar a * x ^ n) :
    ∃ (b : Kˣ) (x : GeneralLinear r K),
      b ^ n = traceDeterminantScalar c g ^ ((r : ℤ) - 1 + 2 * r * c) ∧
        g = scalar (traceDeterminantScalar c g) * x ^ n ∧ IsRegularElliptic (x ^ n) := by
  let d := traceDeterminantScalar c g
  let y := scalar d⁻¹ * g
  have hy : IsRegularElliptic y := isRegularElliptic_center_mul hg (scalarToCenter d⁻¹)
  have hp : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ x : GeneralLinear r (v.adicCompletion K), x ^ n = baseChange K (v.adicCompletion K) r y := by
    filter_upwards [h] with v hv
    obtain ⟨a, b, x, hb, hx⟩ := hv
    obtain ⟨u, hu⟩ := exists_pow_eq_traceDeterminantScalar_inv_mul c _ hb hx
    refine ⟨u, hu.trans ?_⟩
    dsimp only [y, d, traceDeterminantScalar, baseChange, scalar, determinant]
    rw [map_mul, Matrix.GeneralLinearGroup.map_scalar, Matrix.GeneralLinearGroup.map_det]
    conv_rhs => lhs; arg 2; rw [map_inv, map_zpow]
  obtain ⟨x, hx⟩ := exists_gl_pow_of_eventually_gl_pow hζ y hy hp
  obtain ⟨b, hb⟩ := traceDeterminantScalar_center_condition c g hx
  refine ⟨b, x, hb, ?_, hx.symm ▸ hy⟩
  change g = scalar d * x ^ n
  rw [hx, show y = scalar d⁻¹ * g from rfl, map_inv, mul_inv_cancel_left]

end Langlands.KazhdanPatterson
