import Langlands.Covering.KazhdanPatterson.KPEllipticStarSign
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPOddStarScalar
import Langlands.Covering.KazhdanPatterson.KPQuadraticHilbertPairing
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair

/-! # The corrected star lift on scalar translates of elliptic elements -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory LocalClassField
open NormalizedTwoCocycle.Extension (inl sectionMap projection projection_sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)

include hH in
private theorem hilbert_choose (he : Even n) (a b : Fˣ) :
    H a b ^ n.choose 2 = kpSignRootOfUnity he (hilbertSymbol F a b) := by
  have hChoose : n.choose 2 = n / 2 * (n - 1) := by
    obtain ⟨m, hm⟩ := he
    rw [show n = 2 * m by omega, Nat.choose_two_right,
      show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
    simp only [Nat.mul_div_cancel_left _ two_pos]
  have hn0 : n ≠ 0 := NeZero.ne n
  have hPred : n - 1 = 2 * (n / 2 - 1) + 1 := by
    obtain ⟨m, hm⟩ := he
    omega
  rw [hChoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
  change kpSignRootOfUnity he _ ^ (n - 1) = _
  rw [hPred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
private theorem correction_mul (c : ℤ) (hs : ∀ a b, H b a = (H a b)⁻¹)
    (g h : GeneralLinear r F) :
    kpDeterminantStarCorrection H c (g * h) =
      kpDeterminantStarCorrection H c g * kpDeterminantStarCorrection H c h := by
  simp only [kpDeterminantStarCorrection, map_mul, MonoidHom.mul_apply]
  rw [hs (determinant g) (determinant h), ← mul_assoc, mul_assoc (H (determinant g) (determinant g)),
    inv_mul_cancel, mul_one, mul_zpow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
private theorem scalar_section_pow (c : ℤ)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (a : Fˣ) (ha : a ^ n = 1) :
    sectionMap σ (scalar a) ^ n = inl σ
      ((H a a ^ n.choose 2) ^ Fintype.card (KPIndexPair r) *
        (kpDeterminantStarCorrection H c (scalar a : GeneralLinear r F))⁻¹) := by
  let t : Fin r → Fˣ := fun _ => a
  let d := diagonalDeterminant t
  have hw : (∏ p : KPIndexPair r, H (t p.1.1) (t p.1.2) ^ n.choose 2) =
      (H a a ^ n.choose 2) ^ Fintype.card (KPIndexPair r) := by simp [t]
  have hp : torusPairing H c t t ^ n.choose 2 =
      (H a a ^ n.choose 2) ^ Fintype.card (KPIndexPair r) * H d d ^ (c * (n.choose 2 : ℤ)) := by
    rw [torusPairing_apply, mul_pow, ← Finset.prod_pow, ← hw]
    rw [zpow_mul, zpow_natCast]
    congr 1
    exact Finset.prod_subtype _ (by simp) _
  have ht : diagonalUnits (t ^ n) = 1 := by
    rw [show t ^ n = (fun _ => (1 : Fˣ)) by funext i; exact ha,
      diagonalUnits_const_eq_scalar, map_one]
  rw [← diagonalUnits_const_eq_scalar (r := r) a, sectionMap_diagonalUnits_pow σ H c hσ,
    hp, ht, show sectionMap σ 1 = 1 from rfl, mul_one, kpDeterminantStarCorrection,
    determinant_diagonalUnits, ← Nat.choose_two_right, zpow_neg, inv_inv]

include hH in
private theorem comm_choose (he : Even n) (hr : 0 < r) (c : ℤ) (a b : Fˣ) :
    (H a b ^ ((r : ℤ) * (2*c+1) - 1)) ^ n.choose 2 =
      kpSignRootOfUnity he (hilbertSymbol F a b ^ (r-1)) := by
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hilbert_choose hζ H hH he,
    show (r : ℤ) * (2*c+1) - 1 = 2 * (r*c) + ((r-1 : ℕ) : ℤ) by
      rw [Nat.cast_sub hr]; push_cast; ring,
    zpow_add, zpow_mul, ← map_zpow, zpow_ofNat, Int.units_sq, map_one, one_zpow, one_mul,
    zpow_natCast, map_pow]

include hH in
/-- The corrected star lift is unchanged under a scalar root of unity on the elliptic
locus with nonvanishing pairwise sums. -/
theorem star_scalar (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hr : 0 < r) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, (K.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (g : GeneralLinear r F) (hg : IsRegularElliptic g) (hR : kpRootSumDiscriminant g.val ≠ 0)
    (a : Fˣ) (ha : a ^ n = 1) :
    kpTwistedStarMap hn K H c (scalar a * g) = kpTwistedStarMap hn K H c g := by
  let σ := K.pointwiseMul (determinantTwist H c)
  by_cases he : Even n
  case neg =>
    rw [kpTwistedStarMap_scalar_mul_of_odd hn (Nat.not_even_iff_odd.mp he) K H c hA hσ,
      scalarPowerLift, ha, map_one, show sectionMap σ 1 = 1 from rfl, one_mul]
  let x := sectionMap σ (scalar a)
  let y := sectionMap σ g
  let U := kpSignRootOfUnity (F := F) he
  let w := U (hilbertSymbol F a a ^ Fintype.card (KPIndexPair r))
  let b := U (hilbertSymbol F a (determinant g) ^ (r-1))
  let z := kpDeterminantStarCorrection H c (scalar a : GeneralLinear r F)
  have hw : w * w = 1 := by dsimp only [w]; rw [← pow_two, ← map_pow, Int.units_sq, map_one]
  have hx : x ^ n = inl σ (w * z⁻¹) := by
    rw [show x = sectionMap σ (scalar a) from rfl, scalar_section_pow H c σ hσ a ha,
      hilbert_choose hζ H hH he, ← map_pow]
  have hs := hilbertParameter_skew hζ hH
  have hc : ⁅x, y⁆ = inl σ (H a (determinant g) ^ ((r : ℤ) * (2*c+1) - 1)) :=
    commutator_scalar_lift H c σ hσ hs n hn hA a x y rfl
  have hc' : ⁅x, y⁆ ^ n.choose 2 = inl σ b := by
    rw [hc, ← map_pow, comm_choose hζ H hH he hr]
  have hxy := mul_pow_mul_commutatorElement_pow_choose
    (show ⁅x,y⁆ ∈ Subgroup.center σ.Extension from hc.symm ▸ σ.inl_mem_center _) n
  rw [hc', Subgroup.mem_center_iff.mp (σ.inl_mem_center b), hx] at hxy
  have hp : inl σ b * kpNthPowerLift σ n (scalar a * g) = inl σ (w * z⁻¹) * kpNthPowerLift σ n g := by
    rw [← show projection σ (x*y) = scalar a * g by rw [map_mul]; rfl, ← pow_eq_kpNthPowerLift σ hA]
    exact hxy
  let d := kpDeterminantStarCorrection H c g
  let s := U (kpStarSign g)
  unfold kpTwistedStarMap kpStarMap
  rw [dite_eq_left he, dite_eq_left he, correction_mul H c hs, sign_scalar hr g hg hR a,
    map_mul (kpSignRootOfUnity he), map_mul (kpSignRootOfUnity he)]
  change inl σ (z * d) * (inl σ (s * (b * w)) * kpNthPowerLift σ n (scalar a * g)) =
    inl σ d * (inl σ s * kpNthPowerLift σ n g)
  rw [mul_comm b w, ← mul_assoc s w b, map_mul (inl σ) (s*w), mul_assoc, hp]
  simp only [← mul_assoc, ← map_mul (inl σ)]
  congr 2
  calc
    _ = d * s * (w * w) * (z * z⁻¹) := by ac_rfl
    _ = d * s := by rw [hw, mul_inv_cancel, mul_one, mul_one]

end Langlands.KazhdanPatterson.EllipticStar
