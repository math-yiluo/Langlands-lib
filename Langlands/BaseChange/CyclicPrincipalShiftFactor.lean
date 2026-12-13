import Langlands.BaseChange.AuxiliaryUnramifiedIntegers
import Langlands.BaseChange.CyclicInductionTransferFactorShift
import Langlands.BaseChange.CyclicInducedSlopeSumScaling

/-! # The transfer factor and the residue power of the principal-unit shift -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands PadicField.TopologicalData Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

local notation "TF" => F.canonicalTopologicalData
local notation "TE" => E.canonicalTopologicalData
local notation "absE" => LocalField.residueNormalizedAbsoluteValue E.Carrier

/-- In the principal-unit shift, the transfer-factor ratio cancels the
prescribed-slope orbital scaling factor. -/
def CyclicPrincipalShiftFactorStatement : Prop :=
  have := ‹IsScalarTower (Padic p) F.Carrier E.Carrier›;
  ∀ (_he : (TF).ramificationIndex = (TE).ramificationIndex) {r n : ℕ}
    (b : Module.Basis (Fin r) F.Carrier E.Carrier)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ r →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (e₀ : E.Carrier), absE e₀ = 1 → σ e₀ = (-1) ^ (n * (r - 1)) * e₀ →
    ∀ (η : F.Carrierˣ), (TF).ord (η : F.Carrier) = 0 →
      ∀ (x z : GeneralLinear n E.Carrier),
        z.val = x.val + 1 → IsRegularSemisimple (restrictionEmbedding b n x) →
        absE z.val.det = 1 →
        ∀ (a : ℕ), (TE).ord x.val.det = (a : ℤ) →
          inductionTransferFactor b κ σ e₀
              (GeneralLinear.scalar (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom η) * z) *
            cyclicInducedSlopeScalingFactor (n * r) n (TF).residueCardinality (r * a) =
              inductionTransferFactor b κ σ e₀ x

set_option maxHeartbeats 1300000 in
theorem cyclicPrincipalShiftFactor : CyclicPrincipalShiftFactorStatement.{u,v} F E := by
  intro he r n b σ hσ κ hκ e₀ he₀ hsig η hη x z hz hx hzdet a ha
  have hr : Module.finrank F.Carrier E.Carrier = r := by
    simpa using Module.finrank_eq_card_basis b
  have hq := (TF).residueCardinality_eq_pow_finrank (TE) he
  rw [hr] at hq
  let q : ℝ := (TF).residueCardinality
  have hq₀ : 0 < q := by
    change 0 < ((TF).residueCardinality : ℝ)
    exact_mod_cast Nat.zero_lt_one.trans (TF).residueCardinality_gt_one
  have habs : absE x.val.det = q ^ (-((r * a : ℕ) : ℝ)) := by
    have hne : x.val.det ≠ 0 := (determinant x).ne_zero
    rw [(TE).residueNormalizedAbsoluteValue_eq_normalizedAbs, (TE).normalizedAbs_of_ne_zero hne,
      ha, hq, Nat.cast_pow, ← Real.rpow_intCast, ← Real.rpow_natCast]
    change (q ^ (r : ℝ)) ^ ((-(a : ℤ) : ℤ) : ℝ) = _
    rw [← Real.rpow_mul hq₀.le]
    congr 1
    push_cast
    ring
  have hcancel :
      (↑((Real.sqrt (absE x.val.det)) ^ (n * r - n)) : ℂ) *
        cyclicInducedSlopeScalingFactor (n * r) n (TF).residueCardinality (r * a) = 1 := by
    rw [cyclicInducedSlopeScalingFactor, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    change (Real.sqrt (absE x.val.det)) ^ (n * r - n) *
      q ^ (((((n * r : ℕ) : ℝ) - n) / 2) * ((r * a : ℕ) : ℝ)) = 1
    rw [habs, Real.sqrt_eq_rpow, ← Real.rpow_mul hq₀.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, ← Real.rpow_add hq₀]
    calc
      _ = q ^ (0 : ℝ) := by
        congr 1
        rw [Nat.cast_sub (Nat.le_mul_of_pos_right _ hσ.pos)]
        push_cast
        ring
      _ = 1 := Real.rpow_zero q
  rw [inductionTransferFactor_scalar_mul_one_add F E b he σ hσ κ hκ e₀ he₀ hsig η x z hz hx hzdet,
    hη, mul_zero, zpow_zero, one_mul, mul_right_comm, hcancel, one_mul]

end Langlands.BaseChange
