import Langlands.Analysis.Local.CentralQuotientFiniteFiber
import Langlands.Analysis.Local.QuotientTopology

/-! # Compact preimages in a projection from the central quotient -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set _root_.Topology
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection from the center quotient to a stabilizer quotient is continuous. -/
theorem continuous_centralQuotientProjection {H : Subgroup G} (hle : Subgroup.center G ≤ H) :
    Continuous (centralQuotientProjection hle) :=
  (continuous_leftQuotientProjection hle).comp
    (normalLeftQuotientHomeomorph (Subgroup.center G)).symm.continuous

variable [LocallyCompactSpace G]

/-- If a closed subgroup containing the center is compact modulo the center,
compact subsets of its left coset space have compact preimages in the center quotient. -/
def CentralQuotientProjectionCompactStatement (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : Prop :=
  ∀ (H : Subgroup G), IsClosed (H : Set G) → ∀ hle : Subgroup.center G ≤ H,
    IsCompact (univ : Set (LeftQuotient ((Subgroup.center G).subgroupOf H))) →
    ∀ K : Set (LeftQuotient H), IsCompact K → IsCompact (centralQuotientProjection hle ⁻¹' K)

theorem centralQuotientProjectionCompact : CentralQuotientProjectionCompactStatement G := by
  classical
  intro H hH hle hcomp K hK
  let Z := Subgroup.center G
  let R := Z.subgroupOf H
  let Q := G ⧸ Z
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  obtain ⟨D, hD, hDK⟩ := leftQuotient_exists_isCompact_image H hH hK
  let k : H →* Q := (QuotientGroup.mk' Z).comp H.subtype
  have hkr (r : R) (a : H) : k (r.val * a) = k a := by
    rw [map_mul, show k r.val = 1 from (QuotientGroup.eq_one_iff _).2 r.property, one_mul]
  let j := descend R k hkr
  have hj : Continuous j := by
    apply (leftQuotient_isOpenQuotientMap R).isQuotientMap.continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  let L := j '' univ * (QuotientGroup.mk '' D : Set Q)
  have hL : IsCompact L := (hcomp.image hj).mul (hD.image QuotientGroup.continuous_mk)
  refine hL.of_isClosed_subset (hK.isClosed.preimage (continuous_centralQuotientProjection hle)) ?_
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    change leftQuotientMap H g ∈ K at hq
    rw [← hDK] at hq
    obtain ⟨d, hd, hq⟩ := hq
    have hgd : g * d⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hq)
    let a : H := ⟨g * d⁻¹, hgd⟩
    have ha : j (leftQuotientMap R a) = k a := rfl
    have hka : k a ∈ j '' univ := ⟨leftQuotientMap R a, mem_univ _, ha⟩
    have hkD : QuotientGroup.mk d ∈ (QuotientGroup.mk '' D : Set Q) := ⟨d, hd, rfl⟩
    have hprod : k a * QuotientGroup.mk d = QuotientGroup.mk g := by
      change (QuotientGroup.mk (g * d⁻¹) : Q) * QuotientGroup.mk d = QuotientGroup.mk g
      rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]
    rw [← hprod]
    exact Set.mul_mem_mul hka hkD

/-- Pushing a compact-finite measure through this projection preserves compact finiteness. -/
theorem isFiniteMeasureOnCompacts_map_centralQuotientProjection {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hle : Subgroup.center G ≤ H)
    (hcomp : IsCompact (univ : Set (LeftQuotient ((Subgroup.center G).subgroupOf H))))
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ρ : Measure (G ⧸ Subgroup.center G)) [IsFiniteMeasureOnCompacts ρ] :
    IsFiniteMeasureOnCompacts (ρ.map (centralQuotientProjection hle)) := by
  have := leftQuotient_t2Space H hH
  constructor
  intro K hK
  rw [Measure.map_apply (continuous_centralQuotientProjection hle).measurable hK.isClosed.measurableSet]
  exact (centralQuotientProjectionCompact H hH hle hcomp K hK).measure_lt_top

end Langlands.QuotientIntegration
