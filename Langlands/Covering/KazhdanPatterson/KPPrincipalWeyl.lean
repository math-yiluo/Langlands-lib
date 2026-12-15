import Langlands.Covering.KazhdanPatterson.KPPrincipalHaar
import Langlands.Covering.KazhdanPatterson.KPPrimeShiftWeyl
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.BaseChange.RegularSetOpenConull

/-! # Scaling the reciprocal Weyl factor on principal subgroups -/

noncomputable section

namespace Langlands.KazhdanPatterson.PrincipalLayer

open MeasureTheory ValuativeRel BaseChange JacquetLanglands LocalField CharZeroLocalField
open GeneralLinear (determinant)
open BaseChange.AuxiliaryTransfer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} {u : 𝒪[F]} {m : ℕ}
local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F]
local notation "G" => GeneralLinear (r+1) F
local notation "K" => Conductor.principalLevelOpenSubgroup F r
local notation "abv" => residueNormalizedAbsoluteValue F
local notation "q" => (residueCardinality F : ℝ)
local notation "Δ" => kpWeylDiscriminantFactor

private theorem abs_det_chart (hu : Irreducible u) (hm : 0 < m) (X : M) :
    abv (chart hu hm X).val.det = 1 := by
  have hg : chart hu hm X ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) 𝒪[F] := by
    apply (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
    unfold chart
    rw [← map_inv]
    exact ⟨fun i j => Subtype.property _, fun i j => Subtype.property _⟩
  exact residueNormalizedAbsoluteValue_unit F (determinant (chart hu hm X))
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup (FML.ringOfIntegers F) hg))

variable [CharZero F]

private theorem abs_parameter (hu : Irreducible u) : abv (u : F) = q⁻¹ := by
  let P := CharZeroLocalField.padicField F
  have h (T : P.TopologicalData) : ∀ z : (@valuation P.Carrier _ T.valuativeRel).integer,
      Irreducible z → FML.Padic.ord T z.val = 1 := by
    rw [T.eq_canonicalTopologicalData]
    intro z hz
    have hz0 : z.val ≠ 0 := fun h => hz.ne_zero (Subtype.ext h)
    rw [FML.Padic.ord_eq_host_ord_of_ne_zero _ hz0, BushnellKutzko.ord_coe_of_irreducible P hz]
    rfl
  exact residueNormalizedAbsoluteValue_of_ord_one F (h (CharZeroLocalField.topologicalData F) u hu)

set_option maxHeartbeats 600000 in
theorem inv_chart (hu : Irreducible u) (m : ℕ) (X : M)
    (hr : IsRegularSemisimple (chart hu (show 0 < 2 by decide) X)) :
    (Δ (chart hu (show 0 < (m+1)*2 by omega) X))⁻¹ =
      q ^ (m*(r+1)*r) * (Δ (chart hu (show 0 < 2 by decide) X))⁻¹ := by
  let b := chart hu (show 0 < 2 by decide) X
  let y := chart hu (show 0 < (m+1)*2 by omega) X
  have hu0 : (u : F) ≠ 0 := fun e => hu.ne_zero (Subtype.ext e)
  let t := Units.mk0 ((u : F) ^ (m*2)) (pow_ne_zero _ hu0)
  let w := GeneralLinear.scalar t * b
  have hw : w.val = (u : F) ^ (m*2) • b.val := scalar_mul_val t b
  have hs : y.val = w.val + Matrix.scalar (Fin (r+1)) (1 - (u : F) ^ (m*2)) := by
    rw [hw, show Matrix.scalar (Fin (r+1)) (1 - (u : F) ^ (m*2)) =
      (1 - (u : F) ^ (m*2)) • (1 : Matrix (Fin (r+1)) (Fin (r+1)) F) from
        Algebra.algebraMap_eq_smul_one _]
    dsimp [y,b]
    rw [chart_val, chart_val, add_mul, one_mul, pow_add, smul_add, smul_smul, sub_smul, one_smul]
    abel
  have h := congrArg abv (weylDiscriminant_mul_det_pow_eq_of_add_scalar hs
    (show IsRegularSemisimple w from isRegularSemisimple_scalar_mul hr t))
  have hy : abv y.val.det = 1 := abs_det_chart hu _ X
  have hb : abv b.val.det = 1 := abs_det_chart hu _ X
  rw [map_mul, map_pow, hy, one_pow, mul_one, map_mul, map_pow, hw,
    Matrix.det_smul, Fintype.card_fin, map_mul, hb, mul_one, map_pow, map_pow, abs_parameter hu,
    show weylDiscriminant w = weylDiscriminant b from weylDiscriminant_scalar_mul t b,
    Nat.add_sub_cancel, ← pow_mul, ← pow_mul,
    show m*2*((r+1)*r) = (m*(r+1)*r)*2 by ring] at h
  change (Real.sqrt (abv (weylDiscriminant y)))⁻¹ = _ * (Real.sqrt (abv (weylDiscriminant b)))⁻¹
  rw [h, pow_mul _ (m*(r+1)*r) 2, Real.sqrt_mul ((abv).nonneg _),
    Real.sqrt_sq (by positivity), inv_pow, mul_inv_rev, inv_inv]

open MeasureTheory.Measure Conductor

private theorem chart_integral [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (hu : Irreducible u) (hm : 0 < m) :
    (∫ g in K m, (Δ g)⁻¹ ∂μ) = μ.real (K m) * ∫ X, (Δ (chart hu hm X))⁻¹ ∂ν := by
  have hi : LocallyIntegrable (fun g : G => (Δ g)⁻¹) μ :=
    generalLinearInverseDiscriminantLocalIntegrability F _ μ
  have hc := isCompact_principalLevelOpenSubgroup F r m
  have hp := ((K m).isOpen.measure_pos μ ⟨1,(K m).one_mem⟩).ne'
  have he := hi.integrableOn_isCompact hc
  rw [IntegrableOn, principalHaar F r hu hm μ ν, integrable_smul_measure hp hc.measure_ne_top] at he
  rw [principalHaar F r hu hm μ ν, integral_smul_measure,
    integral_map (continuous_chart hu hm).measurable.aemeasurable he.aestronglyMeasurable]
  rfl

/-- Exact geometric growth of the normalized integral at even positive levels. -/
def PrincipalWeylStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r : ℕ) [MeasurableSpace (GeneralLinear (r+1) F)]
    [BorelSpace (GeneralLinear (r+1) F)] (μ : Measure (GeneralLinear (r+1) F)) [μ.IsHaarMeasure],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (∫ g in principalLevelOpenSubgroup F r (m*2), (Δ g)⁻¹ ∂μ) =
        μ.real (principalLevelOpenSubgroup F r (m*2)) *
          (C * (Nat.card 𝓀[F] : ℝ) ^ (m*((r+1)*r)))

set_option maxHeartbeats 600000 in
theorem principalWeyl : PrincipalWeylStatement := by
  intro F _ _ _ _ _ r _ _ μ _
  have := LocalFieldTopology.t2Space F
  let A := Matrix (Fin (r+1)) (Fin (r+1)) 𝒪[F]
  have : CompactSpace A := inferInstanceAs (CompactSpace (Fin (r+1) → Fin (r+1) → 𝒪[F]))
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let ν : Measure A := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let h2 : 0 < 2 := by decide
  let J := principalLevelOpenSubgroup F r 2
  have hr : ∀ᵐ g ∂μ.restrict J, IsRegularSemisimple g := by
    obtain rfl : ‹MeasurableSpace (GeneralLinear (r+1) F)› = borel _ := BorelSpace.measurable_eq
    exact ae_restrict_of_ae (ae_iff.mpr ((regularSemisimpleOpenConull F (r+1)).2 μ))
  have hp := (J.isOpen.measure_pos μ ⟨1,J.one_mem⟩).ne'
  rw [principalHaar F r hu h2 μ ν, ae_ennreal_smul_measure_iff hp] at hr
  have hr' := ae_of_ae_map (continuous_chart hu h2).measurable.aemeasurable hr
  let I := ∫ X, (Δ (chart hu h2 X))⁻¹ ∂ν
  let Q : ℝ := residueCardinality F
  have hQ : 0 < Q := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (residueCardinality_gt_one F))
  have hI : 0 ≤ I := integral_nonneg fun X => inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨I / Q ^ ((r+1)*r), by positivity, ?_⟩
  rintro (_|m) hm
  · omega
  rw [chart_integral μ ν hu (by omega)]
  congr 1
  calc
    _ = ∫ X, Q ^ (m*(r+1)*r) * (Δ (chart hu h2 X))⁻¹ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hr'] with X hX using inv_chart hu m X hX
    _ = I / Q ^ ((r+1)*r) * Q ^ ((m+1)*((r+1)*r)) := by
      rw [integral_const_mul, add_mul m 1, one_mul, pow_add, mul_assoc m]
      change _ * I = _
      field_simp

end Langlands.KazhdanPatterson.PrincipalLayer
