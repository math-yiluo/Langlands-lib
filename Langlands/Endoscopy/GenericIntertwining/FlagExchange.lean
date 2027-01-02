import Langlands.Endoscopy.CoTempered.FlagWallExchange
import Langlands.Endoscopy.GenericIntertwining.RadicalIntegrability
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Transfer from compact orbit volumes to invariant quotient measures -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic
open CoTempered.MainDiagram.Mixed CoTempered.MainDiagram.FlagLiftProducts
open QuotientIntegration Haar _root_.Topology

universe g
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {M : Subgroup G} {P Q : LeviParabolic M} {K : OpenSubgroup G}
attribute [local instance] pairMeasurable CoTempered.MainDiagram.FlagLiftProducts.pairBorel

/-- Exchange at some nonzero compact orbit masses, when both radicals are
covered by compact open subgroups. -/
def HasFlagExchange (hK : IsCompact (K : Set G)) (P Q : LeviParabolic M) : Prop :=
  CoveredPair P Q ∧ ∃ m : LeviParabolic M → LeviParabolic M → ℝ≥0,
    m P Q ≠ 0 ∧ m Q P ≠ 0 ∧
    ExchangeVolumes K.toSubgroup P Q (volumes hK m P Q) (volumes hK m Q P)

variable [SecondCountableTopology G]
set_option maxHeartbeats 900000 in
theorem exists_pos_scale_of_covered (h : CoveredPair P Q)
    {η ξ : Measure (WeylQuotient P.N Q.N 1)}
    (hη : QuotientProperties P Q η) (hξ : QuotientProperties P Q ξ) :
    ∃ a : ℝ≥0, 0 < a ∧ η = a • ξ := by
  let H := (movedRadical P.N 1).subgroupOf Q.N
  have hc : IsClosed (H : Set Q.N) := by
    have he : movedRadical P.N 1 = P.N := by
      ext x
      change (1 : G)⁻¹ * x * (1 : G)⁻¹⁻¹ ∈ P.N ↔ x ∈ P.N
      simp
    unfold H
    rw [he]
    exact P.closed.preimage continuous_subtype_val
  let : LocallyCompactSpace Q.N := Q.closed.locallyCompactSpace
  let : SecondCountableTopology Q.N :=
    TopologicalSpace.Subtype.secondCountableTopology (Q.N : Set G)
  let : LocallyCompactSpace H := hc.locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set Q.N)
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let := leftQuotient_t2Space H hc
  let := leftQuotient_locallyCompactSpace H
  let μ := (Measure.haar : Measure H)
  have hμ := (compactOpenCoverUnimodularity h.2).2 H hc μ
  obtain ⟨hη₀, hηf, hηi⟩ := hη
  obtain ⟨hξ₀, hξf, hξi⟩ := hξ
  obtain ⟨c, hc', he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient H hc μ
    η ξ hη₀ hξ₀ hηi hξi
  exact ⟨c.toNNReal, Real.toNNReal_pos.mpr hc', he⟩

set_option maxHeartbeats 900000 in
theorem HasFlagExchange.exists_scaled {hK : IsCompact (K : Set G)}
    (h : HasFlagExchange hK P Q)
    {ξ : Measure (WeylQuotient P.N Q.N 1)} {ξ' : Measure (WeylQuotient Q.N P.N 1)}
    (hξ : QuotientProperties P Q ξ) (hξ' : QuotientProperties Q P ξ') :
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ HasRadicalExchange K.toSubgroup P Q (a • ξ) (b • ξ') := by
  obtain ⟨cov, m, hp, hq, hx⟩ := h
  have rev : CoveredPair Q P := ⟨cov.2, cov.1⟩
  obtain ⟨a, ha, he⟩ := exists_pos_scale_of_covered cov (regularPair hK (m := m) cov hp) hξ
  obtain ⟨b, hb, hf⟩ := exists_pos_scale_of_covered rev (regularPair hK (m := m) rev hq) hξ'
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← he, ← hf]
  cases hx with
  | of_exchange r => exact .of_exchange r

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
