import Langlands.Stabilization.Local.WeightedPadic.OrbitCapStability

/-! # Retaining a finite set of moving heights -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- A full-region expansion also works on the compact regions, with the same series. -/
theorem orbitCapStability : OrbitCapStability := by
  intro F _ _ _ _ _ X _ m C D hD S hS
  let : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
  let : BorelSpace (rationalPoints X.G ⧸ fixedCenter X) := ⟨rfl⟩
  let : IsClosed (fixedCenter X : Set (rationalPoints X.G)) := m.closed
  let : m.ν.Regular := m.compat.regular
  let e := Induction.quotientInversion (fixedCenter X)
  have : IsFiniteMeasureOnCompacts (m.ν.map e) := by
    constructor
    intro K hK
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  -- A singleton height suffices to place each point in one compact cut.
  have hfull (k x) : MeasurableSet (C.frame.full k x) := by
    have hu : C.frame.full k x = ⋃ b : ℤ, C.frame.cut k x (C.cap b) := by
      ext q
      rw [Set.mem_iUnion]
      constructor
      · intro hq
        obtain ⟨b, hb⟩ := (C.cofinal {orbitMovingHeight X q}).exists
        exact ⟨b, hq, hb (Finset.mem_singleton_self _)⟩
      · rintro ⟨b, hq, -⟩
        exact hq
    rw [hu]
    exact MeasurableSet.iUnion fun b => (C.compact k x (C.cap b)).measurableSet
  -- Here E can be any finite set retaining this entry.
  have stable (h f i j k x) (E : Finset (rationalDiscreteValuationImage X.G))
      (hE : ∀ q, orbitMovingHeight X q ∉ E → D.entry h f i j q = 0) :
      IntegrableOn (D.entry h f i j) (C.frame.full k x) (m.ν.map e) ∧
      (∫ q in C.frame.cut k x E, D.entry h f i j q ∂m.ν.map e) =
        ∫ q in C.frame.full k x, D.entry h f i j q ∂m.ν.map e := by
    have hc : Continuous (D.entry h f i j) := D.continuous h f i j
    have hi : IntegrableOn (D.entry h f i j) (C.frame.cut k x E) (m.ν.map e) :=
      hc.continuousOn.integrableOn_compact (C.compact k x E)
    have heq : (C.frame.full k x).indicator (D.entry h f i j) =
        (C.frame.cut k x E).indicator (D.entry h f i j) := by
      funext q
      by_cases hq : orbitMovingHeight X q ∈ E
      · simp [OrbitCartanFrame.cut, hq, Set.indicator]
      · simp [Set.indicator, hE q hq]
    rw [← integrable_indicator_iff (hfull k x), ← integral_indicator (hfull k x), heq]
    exact ⟨hi.integrable_indicator (C.compact k x E).measurableSet,
      (integral_indicator (C.compact k x E).measurableSet).symm⟩
  -- Retain S itself and transfer the ray limit by eventual equality.
  refine ⟨⟨S, hD, stable, fun h f i j k x => ?_⟩, rfl⟩
  obtain ⟨E, hE⟩ := hD h f i j
  have ht : Tendsto (fun n : ℕ => x.2 + n • (1 : ℤ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b - x.2).toNat] with n hn
    simp only [nsmul_eq_mul, mul_one]
    omega
  apply (hS h f i j k x).congr'
  filter_upwards [ht.eventually (C.cofinal E)] with n hn
  exact congrArg (fun a : ℂ => a - _)
    (stable h f i j k (x + n • C.window.v).1 (C.cap (x.2 + n • (1 : ℤ)))
      (fun q hq => hE q (fun hmem => hq (hn hmem)))).2.symm

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
