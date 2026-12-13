import Langlands.AllFieldBZ.Representation.Classification.SegmentIntervalLinkage
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentCuspidalContent
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts
import Langlands.Group.GL.RankReindex

noncomputable section
set_option autoImplicit false
namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.Segment
open Langlands.GeneralLinear
universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- Keep the base and multiply the number of consecutive twists by the given factor. -/
def expand (Δ : Segment.{uV,uF} T) (m : ℕ) (hm : 0 < m) : Segment.{uV,uF} T :=
  ⟨Δ.base, m * Δ.length, Nat.mul_pos hm Δ.length_pos⟩

theorem expand_degree (Δ : Segment.{uV,uF} T) (m : ℕ) (hm : 0 < m) :
    (Δ.expand m hm).degree = m * Δ.degree := Nat.mul_assoc _ _ _

/-- Aligned offset intervals remain linked after replacing each step by a full segment. -/
theorem isLinked_expand_of_offset {Δ Γ : Segment.{uV,uF} T}
    {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (k : ℤ)
    (he : Γ = Δ.twist (k * (Δ.length : ℝ)))
    (ha : 0 ≤ k + l) (hb : k ≤ m)
    (hc : ¬ (0 ≤ k ∧ k + l ≤ m)) (hd : ¬ (k ≤ 0 ∧ (m : ℤ) ≤ k + l)) :
    (Δ.expand m hm).IsLinked (Γ.expand l hl) := by
  subst Γ
  let s : ℤ := Δ.length
  have hs : 0 < s := by simp [s, Δ.length_pos]
  have h₁ : (Δ.expand m hm).HasIntegralCoordinates Δ.base 0 (m * s - 1) := by
    refine ⟨by simp [expand], by simp [expand, s]⟩
  have h₂ : ((Δ.twist (k * (Δ.length : ℝ))).expand l hl).HasIntegralCoordinates Δ.base
      (k * s) ((k + l) * s - 1) := by
    refine ⟨by simp [expand, twist, s], by simp [expand, twist, s, add_mul]⟩
  have hf := Classification.cuspidalIntegralTwistFreeness.{uF,uV} T
  have hpos : (0 : ℤ) < k * s ↔ 0 < k := by simpa using (show 0 * s < k * s ↔ 0 < k from mul_lt_mul_iff_left₀ hs)
  have hlt : (m : ℤ) * s < (k + l) * s ↔ (m : ℤ) < k + l := mul_lt_mul_iff_left₀ hs
  have hge := mul_nonneg ha hs.le
  have hle := mul_le_mul_of_nonneg_right hb hs.le
  by_cases hk : 0 < k
  · exact (h₁.precedes_of_intervalPrecedes hf h₂ ⟨by omega, by omega, by omega⟩).1
  · have hneg := mul_neg_of_neg_of_pos (show k < 0 by omega) hs
    have hlt' := mul_lt_mul_of_pos_right (show k + l < (m : ℤ) by omega) hs
    exact (h₂.precedes_of_intervalPrecedes hf h₁ ⟨by omega, by omega, by omega⟩).1.symm

private theorem support_of_head_equiv {r : ℕ}
    (A : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hi : letI := T.topology; A.IsIrreducible)
    (Δ : Segment.{uV,uF} T) (h : r = Δ.degree)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π)
    (e : letI := T.topology; Representation.Equiv (π.representation.comp (reindex (finCongr h)).toMonoidHom)
      A.representation) : T.IsSupercuspidalSupport A Δ.cuspidalContent := by
  subst r
  let := T.topology
  rw [reindex_finCongr_rfl] at e
  obtain ⟨B, hB, _, q, hq, _⟩ := hπ
  have hq' : SmoothRep.IsSubquotient π (T.segmentInduced Δ B) :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q, hq⟩
  exact ⟨Δ.length, fun i => Δ.member i, rfl, by simp [Segment.member, Nat.mul_comm],
    T.segmentFactor Δ B, T.segmentFactor_isRepresentedBy Δ hB, hi,
    SmoothRep.IsSubquotient.of_iso_left (SmoothRep.mkIso e) hq'⟩

/-- Equivalent heads after transport to a common degree determine equal segments. -/
theorem eq_of_head_equiv {r : ℕ} {Δ Γ : Segment.{uV,uF} T} (h : r = Δ.degree) (h' : r = Γ.degree)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (σ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (hσ : T.IsSegmentHead Γ σ)
    (e : letI := T.topology; Representation.Equiv (π.representation.comp (reindex (finCongr h)).toMonoidHom)
      (σ.representation.comp (reindex (finCongr h')).toMonoidHom)) : Δ = Γ := by
  subst r
  let := T.topology
  rw [reindex_finCongr_rfl] at e
  have hi : π.IsIrreducible := hπ.choose_spec.2.1
  have h₁ := support_of_head_equiv π hi Δ rfl π hπ (by
    rw [reindex_finCongr_rfl]
    exact Representation.Equiv.refl π.representation)
  have h₂ := support_of_head_equiv π hi Γ h' σ hσ e.symm
  have hc := glSupercuspidalSupportUniqueness F T _ Δ.degree_pos π hi _ _ h₁ h₂
  apply eq_of_support_eq (Classification.cuspidalIntegralTwistFreeness T)
  exact Set.ext fun x => by rw [← mem_cuspidalContent, ← mem_cuspidalContent, hc]

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData.Segment
