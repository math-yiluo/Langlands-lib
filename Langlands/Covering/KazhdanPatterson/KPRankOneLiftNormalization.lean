import Langlands.Covering.KazhdanPatterson.CenterExponent
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
import Langlands.Group.GL.RankOneDeterminant

/-! # The rank-one central index and character lift constant -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

universe u

/-- The determinant identifies the central quotient in rank one with the quotient by
powers of exponent `scalarCenterExponent`, giving the same index. -/
theorem kpRankOne_center_index {F : Type u} [Field F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t u : Fin 1 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hs : ∀ a b, H b a = (H a b)⁻¹) (hr : ∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) :
    (center σ.Extension).index = (powMonoidHom (α := Fˣ) (scalarCenterExponent n 1 c)).range.index := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hz := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  have hu : IsPrimitiveRoot (Units.mk0 ζ (hz.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hz
  let f := determinant.comp (projection σ)
  have hf : Function.Surjective f := by
    intro a
    refine ⟨sectionMap σ (scalar a), ?_⟩
    simp only [f, MonoidHom.comp_apply, projection_sectionMap, Matrix.GeneralLinearGroup.det_scalar,
      Fintype.card_fin, pow_one]
  rw [← Subgroup.index_comap_of_surjective _ hf]
  congr 1
  ext x
  rw [cover_mem_center_iff_scalarCenterExponent σ H c hσ (by decide) hs n (NeZero.pos n) hn
    (fun a => Subtype.ext a.property) hr hu, Subgroup.mem_comap]
  change (∃ a : Fˣ, projection σ x = scalar (a ^ scalarCenterExponent n 1 c)) ↔
    ∃ a : Fˣ, a ^ scalarCenterExponent n 1 c = determinant (projection σ x)
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, RankinSelberg.scalar_determinant_rankOne]⟩

/-- In rank one the lift constant times any nonnegative integral degree whose square
is the central index equals the number of roots in the power fibre. -/
def KPRankOneLiftNormalizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n], (primitiveRoots n F).Nonempty → (n : F) ≠ 0 →
  ∀ (σ : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    (∀ t u : Fin 1 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    (∀ a b, H b a = (H a b)⁻¹) → (∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) →
    ∀ l : ℕ, l ^ 2 = (center σ.Extension).index → kpCharacterLiftConstant F 1 n c * l = n

/-- Combine the scalar centre formula with the local power index. -/
theorem kpRankOneLiftNormalization : KPRankOneLiftNormalizationStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn σ H c hσ hs hr l hl
  rw [kpRankOne_center_index hζ hn σ H c hσ hs hr] at hl
  let d := kpCenterDegree 1 n c
  let m := scalarCenterExponent n 1 c
  have hd : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have he : n = d * m := (Nat.mul_div_cancel' hd).symm
  have heF : (n : F) = d * (m : F) := by rw [he, Nat.cast_mul]
  have hdF : (d : F) ≠ 0 := left_ne_zero_of_mul (heF ▸ hn : (d : F) * m ≠ 0)
  have hmF : (m : F) ≠ 0 := right_ne_zero_of_mul (heF ▸ hn : (d : F) * m ≠ 0)
  have : NeZero m := ⟨fun h => hmF (by simp [h])⟩
  obtain ⟨ζ, hζ⟩ := hζ
  have hz := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  have hcard := (hz.pow (NeZero.pos n) he).card_rootsOfUnity
  let A := LocalField.residueNormalizedAbsoluteValue F
  have had := A.pos hdF
  have ham := A.pos hmF
  have hi : (l : ℝ) ^ 2 = m * (m : ℝ) / A (m : F) := by
    rw [← Nat.cast_pow, hl]
    simpa only [hcard] using (kpLocalUnitPowerIndex F m hmF).2.2.2
  have hlm : Real.sqrt (A (m : F)) * l = m := by
    have hsq : (Real.sqrt (A (m : F)) * l) ^ 2 = (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ham.le, hi, mul_div_cancel₀ _ ham.ne', sq]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  change (d : ℝ) * A (d : F) ^ (-(1 / 2 : ℝ)) * A (n : F) ^ ((↑(1 : ℕ) : ℝ) / 2) * l = n
  rw [Nat.cast_one, Real.rpow_neg had.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    heF, map_mul, Real.sqrt_mul had.le, ← mul_assoc, mul_assoc (d : ℝ),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr had).ne', mul_one, mul_assoc, hlm]
  exact_mod_cast he.symm

end Langlands.KazhdanPatterson
