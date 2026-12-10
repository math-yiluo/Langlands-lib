import Langlands.Representation.Classification.SegmentJacquetCutScalar
import Langlands.Representation.RankinSelberg.SpectralRescaling
import Langlands.Representation.Unitary.Completion

/-! # Uniformizer scalar ratios for two segment cuts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open Classification Geometric GeneralLinear PadicField.TopologicalData RankinSelberg
open scoped BigOperators NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Scalar character of the centered cuspidal class evaluated at the uniformizer. -/
def centeredSegmentUniformizerScalar (Δ : Segment.{uV, uF} T) : ℂ :=
  ((Δ.base.twist (((Δ.length : ℝ) - 1) / 2)).scalarCharacter T.uniformizerUnit : ℂ)

theorem centeredSegmentUniformizerScalar_ne_zero (Δ : Segment.{uV, uF} T) :
    centeredSegmentUniformizerScalar Δ ≠ 0 :=
  ((Δ.base.twist (((Δ.length : ℝ) - 1) / 2)).scalarCharacter T.uniformizerUnit).ne_zero

/-- A unitarizable representative of the centered class gives a unit-modulus
scalar at the uniformizer. -/
theorem centeredSegmentUniformizerScalar_norm_eq_one (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology;
      SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := Δ.rank))
    (hA : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy A)
    (hu : letI := T.topology; IsUnitarizable A.obj.representation) :
    ‖centeredSegmentUniformizerScalar Δ‖ = 1 := by
  let := T.topology
  let ρ := (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base
  obtain ⟨χ, hχ⟩ := SegmentFullJacquet.exists_hasScalarCharacter F T A
  change ‖(ρ.scalarCharacter T.uniformizerUnit : ℂ)‖ = 1
  rw [ρ.scalarCharacter_eq_of_isRepresentedBy A hA χ hχ]
  obtain ⟨b⟩ := hu
  let := A.property.1
  let : Nontrivial A.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear Δ.rank F.Carrier)) A.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : A.obj)
  have hinv := b.invariant (GeneralLinear.scalar T.uniformizerUnit) v v
  rw [hχ] at hinv
  have hn := congrArg (fun z : ℂ => Real.sqrt z.re) hinv
  rw [← b.norm_toNormedCarrier, ← b.norm_toNormedCarrier, map_smul, norm_smul] at hn
  have hn₀ : ‖b.toNormedCarrier v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h => hv (b.toNormedCarrier.map_eq_zero_iff.mp h))
  exact mul_right_cancel₀ hn₀ (hn.trans (one_mul _).symm)

private theorem normalizedAbs_uniformizerUnit :
    (((T.normalizedAbsUnits T.uniformizerUnit : ℝ≥0) : ℝ)) =
      (T.residueCardinality : ℝ)⁻¹ := by
  rw [T.normalizedAbsUnits_coe, T.uniformizerUnit_val, T.normalizedAbs_uniformizer, zpow_neg_one]

private theorem spectralPoint_nat_mul (q n : ℕ) (s : ℂ) :
    spectralPoint q ((n : ℂ) * s) = spectralPoint q s ^ n := by
  rw [spectralPoint, ← mul_neg, Complex.cpow_nat_mul, spectralPoint]

private theorem uniformizerNorm_pow_cpow (n : ℕ) (s : ℂ) :
    (((((T.normalizedAbsUnits T.uniformizerUnit : ℝ≥0) : ℝ) ^ n : ℝ) : ℂ) ^ s) =
      spectralPoint T.residueCardinality s ^ n := by
  let q : ℝ := T.residueCardinality
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have harg : Complex.arg ((q⁻¹ : ℝ) : ℂ) = 0 :=
    Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr hq)
  have hlo : -Real.pi < (n : ℝ) * Complex.arg ((q⁻¹ : ℝ) : ℂ) := by
    rw [harg, mul_zero]
    exact neg_lt_zero.mpr Real.pi_pos
  have hhi : (n : ℝ) * Complex.arg ((q⁻¹ : ℝ) : ℂ) ≤ Real.pi := by
    rw [harg, mul_zero]
    exact Real.pi_pos.le
  rw [normalizedAbs_uniformizerUnit, Complex.ofReal_pow]
  change (((q⁻¹ : ℝ) : ℂ) ^ n) ^ s = _
  rw [← Complex.cpow_nat_mul' hlo hhi, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hq,
    ← Complex.cpow_neg, ← mul_neg, Complex.cpow_nat_mul]
  rfl

/-- The terminal-cut scalar at the uniformizer, expressed using the centered
cuspidal scalar and the mean shift of the terminal segment. -/
theorem segmentCutTwistedScalar_uniformizer (Δ : Segment.{uV, uF} T) (j : ℕ) (s : ℂ) :
    segmentCutTwistedScalar Δ j s T.uniformizerUnit =
      centeredSegmentUniformizerScalar Δ ^ j *
        spectralPoint T.residueCardinality
          (s + ((((Δ.length : ℝ) - j) / 2 : ℝ) : ℂ)) ^ (j * Δ.rank) := by
  let r : ℝ := ((Δ.length : ℝ) - j) / 2
  have hshift : (Δ.length : ℝ) - ((j : ℝ) + 1) / 2 =
      ((Δ.length : ℝ) - 1) / 2 + r := by
    dsimp [r]
    ring
  have hnorm :
      (((((T.normalizedAbsUnits T.uniformizerUnit : ℝ≥0) : ℝ)) ^
        ((j : ℝ) * (Δ.rank : ℝ) * r) : ℝ) : ℂ) =
        spectralPoint T.residueCardinality (r : ℂ) ^ (j * Δ.rank) := by
    rw [normalizedAbs_uniformizerUnit, ← Real.rpow_neg_eq_inv_rpow, ← spectralPoint_ofReal,
      ← spectralPoint_nat_mul]
    congr 1
    push_cast
    ring
  rw [segmentCutTwistedScalar, segmentTerminalScalar, hshift, ← segmentScalarValue_twist,
    uniformizerNorm_pow_cpow, spectralPoint_add T.residueCardinality_gt_one, mul_pow]
  simp only [segmentScalarValue, CuspidalDatum.twist_rank, centeredSegmentUniformizerScalar,
    hnorm]
  rw [mul_assoc]

/-- Scalar of the full terminal cut of the second segment on the open cell. -/
def segmentOpenUniformizerScalar (Δ : Segment.{uV, uF} T) (s : ℂ) : ℂ :=
  centeredSegmentUniformizerScalar Δ ^ Δ.length *
    spectralPoint T.residueCardinality s ^ Δ.degree

theorem segmentCutTwistedScalar_uniformizer_full (Δ : Segment.{uV, uF} T) (s : ℂ) :
    segmentCutTwistedScalar Δ Δ.length s T.uniformizerUnit =
      segmentOpenUniformizerScalar Δ s := by
  rw [segmentCutTwistedScalar_uniformizer]
  simp [segmentOpenUniformizerScalar]

theorem segmentOpenUniformizerScalar_ne_zero (Δ : Segment.{uV, uF} T) (s : ℂ) :
    segmentOpenUniformizerScalar Δ s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (centeredSegmentUniformizerScalar_ne_zero Δ))
    (pow_ne_zero _ (spectralPoint_ne_zero_of_pos
      (Nat.zero_lt_one.trans T.residueCardinality_gt_one) s))

/-- Ratio of the cut scalar to the open scalar. The cut sends `j` entries
of the first segment to the first target block. -/
def segmentPairCutUniformizerRatio (Δ Δ' : Segment.{uV, uF} T) (j : ℕ) (z : ℂ) : ℂ :=
  (centeredSegmentUniformizerScalar Δ / centeredSegmentUniformizerScalar Δ') ^ j *
    spectralPoint T.residueCardinality
      (z + ((((Δ.length : ℝ) + (Δ'.length : ℝ)) / 2 - (j : ℝ) : ℝ) : ℂ)) ^
        (j * Δ.rank)

/-- The product of complementary terminal-cut scalars factors as the open
scalar times a function of the relative twist. -/
theorem segmentPairCutUniformizerRatio_factor (Δ Δ' : Segment.{uV, uF} T)
    (hrank : Δ'.rank = Δ.rank) {j : ℕ} (hj : j ≤ Δ'.length) (s s' : ℂ) :
    segmentCutTwistedScalar Δ j s T.uniformizerUnit *
        segmentCutTwistedScalar Δ' (Δ'.length - j) s' T.uniformizerUnit =
      segmentOpenUniformizerScalar Δ' s' * segmentPairCutUniformizerRatio Δ Δ' j (s - s') := by
  let ω := centeredSegmentUniformizerScalar Δ
  let ω' := centeredSegmentUniformizerScalar Δ'
  have hω : ω ^ j * ω' ^ (Δ'.length - j) = ω' ^ Δ'.length * (ω / ω') ^ j := by
    rw [div_pow, ← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ (centeredSegmentUniformizerScalar_ne_zero Δ'))).2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_comm]
  let q := T.residueCardinality
  have hq := T.residueCardinality_gt_one
  have hs :
      spectralPoint q (s + ((((Δ.length : ℝ) - j) / 2 : ℝ) : ℂ)) ^ (j * Δ.rank) *
        spectralPoint q (s' + ((((Δ'.length : ℝ) - (Δ'.length - j : ℕ)) / 2 : ℝ) : ℂ)) ^
          ((Δ'.length - j) * Δ.rank) =
      spectralPoint q s' ^ (Δ'.length * Δ.rank) *
        spectralPoint q (s - s' + ((((Δ.length : ℝ) + (Δ'.length : ℝ)) / 2 - (j : ℝ) : ℝ) : ℂ)) ^
          (j * Δ.rank) := by
    simp only [← spectralPoint_nat_mul]
    rw [← spectralPoint_add hq, ← spectralPoint_add hq]
    apply congrArg (spectralPoint q)
    simp only [Nat.cast_mul, Nat.cast_sub hj, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  rw [segmentCutTwistedScalar_uniformizer, segmentCutTwistedScalar_uniformizer,
    segmentOpenUniformizerScalar, segmentPairCutUniformizerRatio]
  simp only [Segment.degree, hrank]
  calc
    _ = (ω ^ j * ω' ^ (Δ'.length - j)) *
        (spectralPoint q (s + ((((Δ.length : ℝ) - j) / 2 : ℝ) : ℂ)) ^ (j * Δ.rank) *
          spectralPoint q (s' + ((((Δ'.length : ℝ) - (Δ'.length - j : ℕ)) / 2 : ℝ) : ℂ)) ^
            ((Δ'.length - j) * Δ.rank)) := mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [hω, hs]
      dsimp only [ω, ω', q]
      ac_rfl

/-- The equal-rank cut sum forces the two terminal lengths to be complementary. -/
def DiscretePairGeometricScalarRatioStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
    {n : ℕ} {B : BlockShape n} (hB : B.length = 2) (w : MinimalRepresentatives B B.reverse)
    (Δ : Fin B.length → Segment.{uV, uF} T) (_hΔ : ∀ i, (Δ i).degree = B.size i)
    (s : Fin B.length → ℂ) (j : Fin B.length → ℕ),
    (∀ i, j i ≤ (Δ i).length ∧ firstTargetCut w i = j i * (Δ i).rank) →
    let i₀ := Fin.cast hB.symm (0 : Fin 2)
    let i₁ := Fin.cast hB.symm (1 : Fin 2)
    (Δ i₁).rank = (Δ i₀).rank →
      j i₀ ≤ min (Δ i₀).length (Δ i₁).length ∧
      (∏ i, segmentCutTwistedScalar (Δ i) (j i) (s i) T.uniformizerUnit) =
        segmentOpenUniformizerScalar (Δ i₁) (s i₁) *
          segmentPairCutUniformizerRatio (Δ i₀) (Δ i₁) (j i₀) (s i₀ - s i₁)

theorem segmentPairCutUniformizerRatio_of_twoBlockCuts :
    DiscretePairGeometricScalarRatioStatement.{uF, uV} := by
  intro p hp F T n B hB w Δ hΔ s j hj i₀ i₁ hrank
  have hcut : (j i₀ + j i₁) * (Δ i₀).rank = (Δ i₁).length * (Δ i₀).rank := by
    have h := firstTargetCut_add_of_length_two hB w
    change firstTargetCut w i₀ + firstTargetCut w i₁ = B.size i₁ at h
    rw [(hj i₀).2, (hj i₁).2, ← hΔ i₁, Segment.degree, hrank, ← Nat.add_mul] at h
    exact h
  have hsum : j i₀ + j i₁ = (Δ i₁).length := Nat.eq_of_mul_eq_mul_right (Δ i₀).rank_pos hcut
  have hj₁ : j i₀ ≤ (Δ i₁).length := by omega
  refine ⟨le_min (hj i₀).1 hj₁, ?_⟩
  rw [← Equiv.prod_comp (finCongr hB.symm), Fin.prod_univ_two]
  change segmentCutTwistedScalar (Δ i₀) (j i₀) (s i₀) T.uniformizerUnit *
      segmentCutTwistedScalar (Δ i₁) (j i₁) (s i₁) T.uniformizerUnit = _
  rw [show j i₁ = (Δ i₁).length - j i₀ by omega]
  exact segmentPairCutUniformizerRatio_factor (Δ i₀) (Δ i₁) hrank hj₁ (s i₀) (s i₁)

end Langlands.NormalizedIntertwining
