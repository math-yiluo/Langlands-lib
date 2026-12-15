import Langlands.Representation.Classification.SegmentHeadExponentGap

/-! Real center exponents of segments, read off the scalar-uniformizer norm of the
base, and the constraint that precedence imposes on them. -/

noncomputable section

namespace Langlands.Classification.SegmentCenter

open GeneralLinear PadicField.TopologicalData
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- `e` is the real center exponent of the segment `Γ = [ρ, ν^(m-1) ρ]`: the
twist `ν^((m-1)/2 - e) ρ` has scalar-uniformizer norm one. When the special head
of `Γ` has unitary exponent `e`, this holds (`hasCenter_of_isSegmentHead`). -/
def HasCenter (Γ : T.Segment.{uV, uF}) (e : ℝ) : Prop :=
  (Γ.base.twist (((Γ.length : ℝ) - 1) / 2 - e)).scalarUniformizerNorm = 1

theorem HasCenter.twist {Γ : T.Segment.{uV, uF}} {e : ℝ} (h : HasCenter Γ e) (x : ℝ) :
    HasCenter (Γ.twist x) (e + x) := by
  unfold HasCenter at h ⊢
  rw [Segment.twist_length]
  change ((Γ.base.twist x).twist (((Γ.length : ℝ) - 1) / 2 - (e + x))).scalarUniformizerNorm = 1
  rw [CuspidalDatum.twist_twist]
  convert h using 3
  ring

/-- The center exponent is unique. -/
theorem HasCenter.unique {Γ : T.Segment.{uV, uF}} {e e' : ℝ} (h : HasCenter Γ e)
    (h' : HasCenter Γ e') : e = e' := by
  have := Γ.base.strictAnti_scalarUniformizerNorm_twist.injective (h.trans h'.symm)
  linarith

set_option maxHeartbeats 900000 in
/-- A segment whose special head has a unitary exponent has that exponent as center. -/
theorem hasCenter_of_isSegmentHead (Δ : T.Segment.{uV, uF})
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π)
    (u : letI := T.topology; UnitaryExponentData (T.determinantNorm Δ.degree) π.representation) :
    HasCenter Δ u.exponent := by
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

/-- If `Γ₁` precedes `Γ₂`, their centers satisfy `e₁ + 1 ≤ e₂`, and `e₂ - e₁` is a
positive integer plus half the difference of the lengths. -/
theorem HasCenter.precedes {Γ₁ Γ₂ : T.Segment.{uV, uF}} {e₁ e₂ : ℝ}
    (h₁ : HasCenter Γ₁ e₁) (h₂ : HasCenter Γ₂ e₂) (h : Γ₁.Precedes Γ₂) :
    e₁ + 1 ≤ e₂ ∧ ∃ k : ℕ, e₂ - e₁ = k + ((Γ₂.length : ℝ) - Γ₁.length) / 2 := by
  obtain ⟨k, hk, hbase⟩ := h.2
  have hend : Γ₁.length < k + Γ₂.length := by
    by_contra hn
    exact h.1.2.1 (PadicField.TopologicalData.Segment.support_subset_of_base_shift hbase (by omega))
  have hb' : (Γ₁.base.twist ((((Γ₂.length : ℝ) - 1) / 2 - e₂) + k)).scalarUniformizerNorm = 1 := by
    have := h₂
    unfold HasCenter at this
    rwa [hbase, CuspidalDatum.twist_twist] at this
  have he := Γ₁.base.strictAnti_scalarUniformizerNorm_twist.injective (h₁.trans hb'.symm)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hend' : (Γ₁.length : ℝ) + 1 ≤ k + Γ₂.length := by
    exact_mod_cast (show Γ₁.length + 1 ≤ k + Γ₂.length from hend)
  refine ⟨by linarith, k, by linarith⟩

/-- Precedence forbids a center gap below one. -/
theorem HasCenter.not_precedes_of_lt {Γ₁ Γ₂ : T.Segment.{uV, uF}} {e₁ e₂ : ℝ}
    (h₁ : HasCenter Γ₁ e₁) (h₂ : HasCenter Γ₂ e₂) (h : e₂ < e₁ + 1) :
    ¬ Γ₁.Precedes Γ₂ :=
  fun hp => by linarith [(h₁.precedes h₂ hp).1]

end Langlands.Classification.SegmentCenter
