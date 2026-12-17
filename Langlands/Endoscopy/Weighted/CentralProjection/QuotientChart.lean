import Langlands.Analysis.Local.QuotientCompactOpenOrbitStatement

/-! # One orbit of a central covering on a left quotient -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MeasureTheory MeasureTheory.Measure Topology

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The stabilizer in the covering group of the coset represented by `a`. -/
def IsStabilizer (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G) : Prop :=
  ∀ h : H, h ∈ S ↔ a * j h * a⁻¹ ∈ T

/-- The orbit map on quotients for the representative `a`. -/
def chart {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G}
    (hs : IsStabilizer j T S a) : LeftQuotient S → LeftQuotient T :=
  Quotient.map' (fun h => a * j h) (by
    intro x y h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa only [map_mul, map_inv, mul_inv_rev, mul_assoc] using (hs _).mp h)

/-- Local product on the ambient group and matching Haar normalizations on the
ambient groups and on the two stabilizers. -/
structure LocalProduct (j : H →* G) (T : Subgroup G) (S : Subgroup H) (a : G)
    [TopologicalSpace G] [TopologicalSpace H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace T] [MeasurableSpace S]
    (dg : Measure G) (dh : Measure H) (dt : Measure T) (ds : Measure S) where
  central : Set G
  one_mem : 1 ∈ central
  central_mem : ∀ z ∈ central, a * z * a⁻¹ ∈ T
  K : OpenSubgroup G
  V : OpenSubgroup H
  compactK : IsCompact (K : Set G)
  compactV : IsCompact (V : Set H)
  product : ∀ k, k ∈ K ↔ ∃ z ∈ central, ∃ v ∈ V, k = z * j v
  factor : ENNReal
  pos : 0 < factor
  finite : factor < ⊤
  ambient : dg (K : Set G) = factor * dh (V : Set H)
  stabilizer : dt {t : T | a⁻¹ * t.val * a ∈ K} = factor * ds {s : S | s.val ∈ V}

/-- A matched central factor cancels on an entire orbit, including its
quotient measure. -/
def QuotientChartStatement : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* G), Continuous j → ∀ (T : Subgroup G) (S : Subgroup H),
    IsClosed (T : Set G) → IsClosed (S : Set H) →
    ∀ [MeasurableSpace T] [BorelSpace T] [MeasurableSpace S] [BorelSpace S]
      [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
      [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
      (dg : Measure G) (dh : Measure H) (dt : Measure T) (ds : Measure S)
      [IsHaarMeasure dg] [dg.Regular] [IsHaarMeasure dh] [dh.Regular]
      [IsHaarMeasure dt] [dt.Regular] [IsMulRightInvariant dt]
      [IsHaarMeasure ds] [ds.Regular] [IsMulRightInvariant ds]
      (ν : Measure (LeftQuotient T)) (ν' : Measure (LeftQuotient S)),
      IsCompatible T dg dt ν → IsCompatible S dh ds ν' →
      ∀ (a : G) (hs : IsStabilizer j T S a), LocalProduct j T S a dg dh dt ds →
        IsOpenEmbedding (chart hs) ∧ ν'.map (chart hs) = ν.restrict (Set.range (chart hs))

end Langlands.Endoscopy.Weighted.CentralProjection
