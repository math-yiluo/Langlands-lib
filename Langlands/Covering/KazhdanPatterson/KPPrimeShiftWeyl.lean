import Langlands.Covering.KazhdanPatterson.KPPrimeJordanShift
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant
import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.BaseChange.CyclicInductionTransferFactorShift
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.LocalField.PadicResidueNormalization

/-! # The Weyl factor for an integral scalar shift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open ValuativeRel AffineGeneric IntegralMatrixReduction _root_.Matrix GeneralLinearGroup
open BaseChange JacquetLanglands LocalField Unramified CharZeroLocalField
open BaseChange.ResidueRigidity BaseChange.AuxiliaryTransfer

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {n d : ℕ}
local notation "J" => integralSubgroup (Fin d) 𝒪[L]
local notation "v" => valuation L
local notation "abv" => residueNormalizedAbsoluteValue L
local notation "Δ" => kpWeylDiscriminantFactor

private theorem abs_weyl_unit {g : GeneralLinear d L} (hg : g ∈ J)
    (hr : Irreducible (reduce g.val).charpoly) : abv (weylDiscriminant g) = 1 := by
  obtain ⟨G, rfl⟩ := (mem_range_integralMap_iff g).2 ((mem_integralSubgroup _ _ _).1 hg)
  apply residueNormalizedAbsoluteValue_eq_one
  apply valuation_weylDiscriminant_eq_one
  have he : reduce (integralMap G).val = (GeneralLinearGroup.map (IsLocalRing.residue 𝒪[L]) G).val := by
    ext i j
    exact resOf_coe (G i j)
  rw [he] at hr
  exact PerfectField.separable_of_irreducible hr

private theorem abs_det_unit {g : GeneralLinear d L} (hg : g ∈ J) : abv g.val.det = 1 :=
  residueNormalizedAbsoluteValue_unit L (determinant g)
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup (FML.ringOfIntegers L) hg))

variable [CharZero L]

private theorem abs_uniformizer {π : 𝒪[L]} (hπ : Irreducible π) :
    abv (π : L) = (residueCardinality L : ℝ)⁻¹ := by
  let P := CharZeroLocalField.padicField L
  have h (T : P.TopologicalData) : ∀ z : (@valuation P.Carrier _ T.valuativeRel).integer,
      Irreducible z → FML.Padic.ord T z.val = 1 := by
    rw [T.eq_canonicalTopologicalData]
    intro z hz
    have hz0 : z.val ≠ 0 := fun h => hz.ne_zero (Subtype.ext h)
    rw [FML.Padic.ord_eq_host_ord_of_ne_zero _ hz0, BushnellKutzko.ord_coe_of_irreducible P hz]
    rfl
  apply residueNormalizedAbsoluteValue_of_ord_one
  exact h (CharZeroLocalField.topologicalData L) π hπ

private theorem abs_weyl_shift {π : 𝒪[L]} (hπ : Irreducible π) (a : ℕ) {η : L}
    (hη : v (η - 1) < 1) {u b : GeneralLinear d L} (hu : u ∈ J) (hb : b ∈ J)
    (hir : Irreducible (reduce b.val).charpoly) (he : u.val = η • (1 + (π : L) ^ a • b.val)) :
    abv (weylDiscriminant u) = (((residueCardinality L : ℝ)⁻¹ ^ a) ^ d) ^ (d - 1) := by
  have hv : v η = 1 := ((valuation L).map_eq_of_sub_lt (x := 1) (y := η) (by rwa [map_one])).trans (map_one _)
  have h0 : η ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hv]; exact one_ne_zero)
  have hπ0 : (π : L) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let t := Units.mk0 (η * (π : L) ^ a) (mul_ne_zero h0 (pow_ne_zero _ hπ0))
  let w := GeneralLinear.scalar t * b
  have hw : w.val = (η * (π : L) ^ a) • b.val := by
    change Matrix.scalar (Fin d) (η * (π : L) ^ a) * b.val = _
    ext i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul]
    rfl
  have hs : u.val = w.val + Matrix.scalar (Fin d) η := by
    rw [he, hw, smul_add, smul_smul, add_comm]
    congr 1
    exact (Algebra.algebraMap_eq_smul_one η).symm
  have hr : IsRegularSemisimple b := PerfectField.separable_of_irreducible
    (irreducible_charpoly_of_reduce ((mem_integralSubgroup _ _ _).mp hb).1 hir)
  have h := congrArg abv (weylDiscriminant_mul_det_pow_eq_of_add_scalar hs
    (isRegularSemisimple_scalar_mul hr t))
  rw [map_mul, map_pow, abs_det_unit hu, one_pow, mul_one, map_mul, map_pow, hw,
    Matrix.det_smul, Fintype.card_fin, map_mul, abs_det_unit hb, mul_one, map_pow, map_mul,
    residueNormalizedAbsoluteValue_eq_one hv, one_mul, map_pow, abs_uniformizer hπ,
    show weylDiscriminant w = weylDiscriminant b from weylDiscriminant_scalar_mul t b,
    abs_weyl_unit hb hir, one_mul] at h
  exact h

private theorem sqrt_cancel {q : ℝ} (hq : 0 < q) (a d : ℕ) (hd : 0 < d) :
    Real.sqrt (((q⁻¹ ^ a) ^ d) ^ (d - 1)) * q ^ (((d : ℝ) - 1) / 2 * ((a * d : ℕ) : ℝ)) = 1 := by
  rw [← pow_mul, ← pow_mul, inv_pow, Real.sqrt_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul hq.le]
  have he : (((a * d * (d - 1) : ℕ) : ℝ) * (1 / 2)) =
      ((d : ℝ) - 1) / 2 * ((a * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [← Nat.mul_assoc, he, inv_mul_cancel₀ (by positivity)]

/-- The Weyl factor at the regular total power cancels the positive slope multiplier
for a shift with irreducible reduction. -/
def KPPrimeShiftWeyl (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (d n : ℕ) : Prop :=
  0 < d → n.Coprime (residueChar L) → ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    g ∈ integralSubgroup (Fin d) 𝒪[L] → u ∈ integralSubgroup (Fin d) 𝒪[L] →
    IsRegularSemisimple (g ^ n) → s.val ^ n = algebraMap L _ x →
    Irreducible (reduce g.val).charpoly →
    ∀ (π : 𝒪[L]) (a : ℕ) (η : L) (b : GeneralLinear d L), Irreducible π →
      valuation L (η - 1) < 1 → b ∈ integralSubgroup (Fin d) 𝒪[L] →
      Irreducible (reduce b.val).charpoly → u.val = η • (1 + (π : L) ^ a • b.val) →
      (Δ (g ^ n) : ℂ) * cyclicInducedSlopeScalingFactor d 1 (residueCardinality L) (a * d) = Δ g

set_option maxHeartbeats 600000 in
theorem kpPrimeShiftWeyl : KPPrimeShiftWeyl L d n := by
  intro hd hn g s u x hj hg hu hr hx hirg π a η b hπ hη hb hirb he
  have hp : g ^ n = GeneralLinear.scalar x * u ^ n := by
    rw [(hj.pow n).1, show s ^ n = GeneralLinear.scalar x by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hx]
      rfl]
  have hru : IsRegularSemisimple (u ^ n) := by
    have h := isRegularSemisimple_scalar_mul hr x⁻¹
    rw [hp, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h
    exact h
  have hΔ : Δ (g ^ n) = Δ u := by
    rw [hp, ← kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime u
      (residueNormalizedAbsoluteValue_eq_one (valuation_natCast_eq_one L
        ((residueChar_prime L).coprime_iff_not_dvd.mp hn.symm)))
      ⟨_, (residueChar_prime L).pos, hn, hj.2.2.2⟩ hru]
    simp only [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
  rw [hΔ, kpWeylDiscriminantFactor, abs_weyl_shift hπ a hη hu hb hirb he,
    kpWeylDiscriminantFactor, abs_weyl_unit hg hirg, Real.sqrt_one,
    cyclicInducedSlopeScalingFactor, Nat.cast_one, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (sqrt_cancel (by exact_mod_cast
    (Nat.zero_lt_of_lt (residueCardinality_gt_one L))) a d hd)

end Langlands.KazhdanPatterson
