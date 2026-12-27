import Langlands.Endoscopy.Weighted.CoverUnitOrbit
import Langlands.Endoscopy.Weighted.CoverAgreement
import Langlands.Analysis.Local.QuotientFiberMass
import Langlands.Endoscopy.Weighted.WeightedCount

/-! # The covering stabilizer mass in terms of finite indices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection
open MeasureTheory QuotientIntegration ActionOrbital SimultaneousTransfer RationalLie
open scoped ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w x y z
variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
  {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G} {K : OpenSubgroup G} {J : OpenSubgroup H}

/-- The two largest compact subgroups, with no choice of measures. -/
structure StabilizerUnits (T : Subgroup G) (S : Subgroup H) where
  U : Subgroup T
  V : Subgroup S
  compact : IsCompact (U : Set T)
  compact' : IsCompact (V : Set S)
  largest : ∀ L : Subgroup T, IsCompact (L : Set T) → L ≤ U
  largest' : ∀ L : Subgroup S, IsCompact (L : Set S) → L ≤ V

namespace StabilizerUnits
variable (D : StabilizerUnits T S)

def original (K : OpenSubgroup G) (a : G) : ℕ :=
  (cosetStabilizer G T K.toSubgroup a).relIndex D.U

def covering (J : OpenSubgroup H) : ℕ := (J.toSubgroup.subgroupOf S).relIndex D.V

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
  {dg : Measure G} [dg.IsHaarMeasure]
  {dh : Measure H} [dh.IsHaarMeasure]
  (m : OrbitMeasure dg T) (n : OrbitMeasure dh S)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] in
theorem cover_mass (hc : IsCompact (J : Set H)) (hj : dh (J : Set H) = 1) :
    n.ν (compactOpenQuotientOrbit S J) * n.dh (D.V : Set S) = D.covering J := by
  let L := J.toSubgroup.subgroupOf S
  have ho : IsOpen (L : Set S) := J.isOpen.preimage continuous_subtype_val
  have hl : L ≤ D.V := D.largest' L (n.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
  have he := Langlands.Haar.relIndex_mul_measure n.dh D.V L D.compact'
    (Subgroup.isOpen_mono hl ho) ho hl
  have hm := (n.compat.measure_openSubgroup_eq_mul n.closed J).symm.trans hj
  rw [← he, mul_comm, mul_assoc, hm, mul_one]
  rfl

variable [j.range.Normal] (level : ∀ h, h ∈ J ↔ j h ∈ K) (hs : IsStabilizer j T S a)
  (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set H))
  (hc : Continuous j) (hg : dg (K : Set G) = 1) (hh : dh (J : Set H) = 1)
  (hu : CompactUnit m.dh) (hn : NormalizedHaar.{w,u,x,v,y,z} j T S a m.ν n.ν)

include level hs hK hc hg hu hn in
omit [dh.IsHaarMeasure] in
theorem original_mass : (D.original K a : ℝ≥0∞) =
    (Nat.card (unitPieces j T a K J) : ℝ≥0∞) * n.ν (compactOpenQuotientOrbit S J) := by
  obtain ⟨U, hU, hm, hv⟩ := hu
  have he : U = D.U := le_antisymm (D.largest U hU) (hm _ D.compact)
  rw [he] at hv
  exact (LieSumData.mass_eq_index T K m.closed hK dg m.dh m.ν m.compat hg D.U D.compact D.largest hv a).symm.trans
    (UnitPieces.mass level hs hK hc hn m.compat.right_invariant)

include level hs hK hJ hc hg hh hu hn in
/-- A formula without division, valid before assuming that the covering
stabilizer has standard mass. -/
theorem measure : (D.original K a : ℝ≥0∞) * n.dh (D.V : Set S) =
    ↑(Nat.card (unitPieces j T a K J) * D.covering J) := by
  rw [D.original_mass m n level hs hK hc hg hu hn, mul_assoc, D.cover_mass n hJ hh, Nat.cast_mul]

include level hs hK hc hg hh hu hn in
theorem original_ne : (D.original K a : ℝ≥0∞) ≠ 0 := by
  obtain ⟨P⟩ := normalizedHaar j T S a m.ν n.ν hs hn
  have := (UnitPieces.finite level hs hK (matched_chart hc P hs).1.isOpenMap).to_subtype
  have : Nonempty (unitPieces j T a K J) := ⟨⟨_, 1, K.one_mem, rfl⟩⟩
  rw [D.original_mass m n level hs hK hc hg hu hn]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') ?_
  intro h
  have hm := (n.compat.measure_openSubgroup_eq_mul n.closed J).symm.trans hh
  rw [h, mul_zero] at hm
  exact zero_ne_one hm

include level hs hK hJ hc hg hh hu hn in
/-- The exact arithmetic condition for the ordinary mass-one convention. -/
theorem compact_iff : CompactUnit n.dh ↔
    D.original K a = Nat.card (unitPieces j T a K J) * D.covering J := by
  have he := D.measure m n level hs hK hJ hc hg hh hu hn
  constructor
  · rintro ⟨V, hV, hm, hv⟩
    have ev : V = D.V := le_antisymm (D.largest' V hV) (hm _ D.compact')
    rw [ev] at hv
    rw [hv, mul_one] at he
    exact Nat.cast_injective (R := ℝ≥0∞) he
  · intro h
    refine ⟨D.V, D.compact', D.largest', ?_⟩
    apply (ENNReal.mul_right_inj (D.original_ne m n level hs hK hc hg hh hu hn)
      (ENNReal.natCast_ne_top _)).mp
    rw [he, ← h, mul_one]

end StabilizerUnits
end Langlands.Endoscopy.Weighted.CentralProjection
