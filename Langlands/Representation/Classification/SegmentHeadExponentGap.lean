import Langlands.Representation.Classification.CuspidalScalarNorm
import Langlands.Representation.Classification.LinkedSegmentHeadExponentProof

/-! Precedence gives a unit gap between the real exponents of special heads. -/

noncomputable section

namespace Langlands.Classification

open GeneralLinear
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

set_option maxHeartbeats 900000 in
private theorem centeredBase_scalarUniformizerNorm (Δ : T.Segment.{uV, uF})
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π)
    (u : letI := T.topology; UnitaryExponentData (T.determinantNorm Δ.degree) π.representation) :
    (Δ.base.twist (((Δ.length : ℝ) - 1) / 2 - u.exponent)).scalarUniformizerNorm = 1 := by
  let := T.topology
  let m := Δ.length
  let r := Δ.rank
  let a : ℝ := ((m : ℝ) - 1) / 2
  let z := LocalFactor.PadicAbelian.uniformizerUnit T
  let t := T.normalizedAbs z
  let c := Δ.base.scalarUniformizerNorm
  have ht : 0 < t := T.normalizedAbs_pos (Units.ne_zero z)
  let ω := Δ.base.scalarCharacter
  have hscalar := (segmentConstituentCentralCharacter F T Δ ω Δ.base.representative
    Δ.base.isRepresentedBy_representative Δ.base.scalarCharacter_acts).2.2 π
      (Or.inr hπ.isSegmentQuotient)
  let : π.representation.IsIrreducible := hπ.choose_spec.2.1
  let : Nontrivial π := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear Δ.degree F.Carrier)) π.representation.asModule
  have hnorm := unitaryExponentScalarNorm (GeneralLinear Δ.degree F.Carrier) π
    (T.determinantNorm Δ.degree) π.representation u (scalar z) _ (hscalar z)
  change ‖((ω z : ℂ) ^ m * (T.determinantPowerCharacter Δ.degree a (scalar z) : ℂ))‖ =
    (((T.determinantNorm Δ.degree) (scalar z) : ℝ≥0) : ℝ) ^ u.exponent at hnorm
  rw [norm_mul, norm_pow, T.norm_determinantPowerCharacter_scalar, T.determinantNorm_scalar] at hnorm
  have hnorm' : c ^ m * t ^ ((m * r : ℕ) * a) = (t ^ (m * r)) ^ u.exponent := hnorm
  have hpow (x : ℝ) : (t ^ ((r : ℝ) * x)) ^ m = t ^ ((m * r : ℕ) * x) := by
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    ring
  have hroot :
      (c * t ^ ((r : ℝ) * a)) ^ m = (t ^ ((r : ℝ) * u.exponent)) ^ m := by
    rw [mul_pow, hpow a, hpow u.exponent, Real.rpow_natCast_mul ht.le (m * r) u.exponent]
    exact hnorm'
  have hcx : c * t ^ ((r : ℝ) * a) = t ^ ((r : ℝ) * u.exponent) :=
    (pow_left_inj₀ (mul_nonneg Δ.base.scalarUniformizerNorm_pos.le (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg ht.le _) Δ.length_pos.ne').mp hroot
  have htq : t = (T.residueCardinality : ℝ)⁻¹ := by
    change T.normalizedAbs T.uniformizer = _
    rw [T.normalizedAbs_uniformizer, zpow_neg_one]
  change (Δ.base.twist (a - u.exponent)).scalarUniformizerNorm = 1
  rw [Δ.base.scalarUniformizerNorm_twist, neg_mul, Real.rpow_neg_eq_inv_rpow, ← htq]
  rw [show (r : ℝ) * (a - u.exponent) = r * a + -(r * u.exponent) by ring,
    Real.rpow_add ht, ← mul_assoc, hcx, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]

set_option maxHeartbeats 900000 in
/-- Precedence of two cuspidal segments forces a gap of at least one between
the exponents that make their special heads unitarizable. -/
theorem segmentHeadExponent_add_one_le_of_precedes (Δ Γ : T.Segment.{uV, uF})
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (τ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (hτ : T.IsSegmentHead Γ τ)
    (u : letI := T.topology; UnitaryExponentData (T.determinantNorm Δ.degree) π.representation)
    (v : letI := T.topology; UnitaryExponentData (T.determinantNorm Γ.degree) τ.representation)
    (h : Δ.Precedes Γ) :
    u.exponent + 1 ≤ v.exponent := by
  obtain ⟨k, hk, hbase⟩ := h.2
  have hend : Δ.length < k + Γ.length := by
    by_contra hn
    exact h.1.2.1 (PadicField.TopologicalData.Segment.support_subset_of_base_shift hbase (by omega))
  let a : ℝ := ((Δ.length : ℝ) - 1) / 2 - u.exponent
  let b : ℝ := ((Γ.length : ℝ) - 1) / 2 - v.exponent
  have ha : (Δ.base.twist a).scalarUniformizerNorm = 1 :=
    centeredBase_scalarUniformizerNorm T Δ π hπ u
  have hb : (Γ.base.twist b).scalarUniformizerNorm = 1 :=
    centeredBase_scalarUniformizerNorm T Γ τ hτ v
  have hb' : (Δ.base.twist (b + k)).scalarUniformizerNorm = 1 := by
    rwa [← PadicField.TopologicalData.CuspidalDatum.twist_twist, ← hbase]
  have he := Δ.base.strictAnti_scalarUniformizerNorm_twist.injective (ha.trans hb'.symm)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hend' : (Δ.length : ℝ) + 1 ≤ k + Γ.length := by
    exact_mod_cast (show Δ.length + 1 ≤ k + Γ.length from hend)
  dsimp only [a, b] at he
  linarith

/-- Special heads whose real exponents differ by less than one have unlinked segments. -/
theorem segmentHead_not_linked_of_abs_exponent_sub_lt_one (Δ Γ : T.Segment.{uV, uF})
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (τ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (hτ : T.IsSegmentHead Γ τ)
    (u : letI := T.topology; UnitaryExponentData (T.determinantNorm Δ.degree) π.representation)
    (v : letI := T.topology; UnitaryExponentData (T.determinantNorm Γ.degree) τ.representation)
    (h : |u.exponent - v.exponent| < 1) : ¬ Δ.IsLinked Γ := by
  intro hlink
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  rcases hlink.precedes_or_precedes with hp | hp
  · have := segmentHeadExponent_add_one_le_of_precedes T Δ Γ π τ hπ hτ u v hp
    linarith
  · have := segmentHeadExponent_add_one_le_of_precedes T Γ Δ τ π hτ hπ v u hp
    linarith

end Langlands.Classification
