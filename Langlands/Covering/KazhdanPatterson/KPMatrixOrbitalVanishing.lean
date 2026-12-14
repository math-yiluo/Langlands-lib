import Langlands.Covering.KazhdanPatterson.KPClassPowerLifts
import Langlands.Covering.KazhdanPatterson.KPGeometricDensity
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.HarmonicAnalysis.Distribution.ClassCutoffDetection
import Langlands.Representation.Hecke.LocalFieldPowerContraction

/-! # From level Hecke matrix traces to vanishing of covered orbital integrals -/

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Shimura Shimura.LevelHecke
open NormalizedTwoCocycle.Extension (projection)
open QuotientIntegration TraceFormula

attribute [local instance] trivialCoefficientAction

/-- A realization at a compact open level where matrix representations through
size `d` separate the algebra and all traces through size `d²` vanish on the test. -/
def HasTraceZeroCorner {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (f : SchwartzBruhat G) : Prop :=
  ∃ (L : CompactOpenLevel G) (a : LevelHeckeAlgebra ℂ L.subgroup) (d : ℕ),
    (∀ g, Hecke.LevelCorner.toCorner μ L.openSubgroup L.isCompact a g = f g) ∧
    MatrixSeparation L d ∧ ∀ m ≤ d*d,
      ∀ φ : LevelHeckeAlgebra ℂ L.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ, (φ a).trace = 0

theorem HasTraceZeroCorner.integral_eq_zero {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {f : SchwartzBruhat G} (hf : HasTraceZeroCorner μ f) (hc : HasPowerContraction G)
    {T : G → ℤ} (ht : IsLocallyConstant T) (hl : HasClassPowerLifts T) :
    (∫ g, f g * (T g : ℂ) ∂μ) = 0 := by
  obtain ⟨L, a, d, he, hs, h⟩ := hf
  simpa only [he] using hs.integral_eq_zero_of_contraction μ hc a h ht hl

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

set_option maxHeartbeats 1500000 in
/-- Matrix trace vanishing at a separating level forces all good regular orbital
integrals to vanish, for every system of compatible measures. -/
theorem kpGoodRegularOrbitalVanishing_of_traceZeroCorner (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      HasTraceZeroCorner μ f → KPGoodRegularOrbitalVanishing (projection σ) μ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.nonarchimedeanGroup
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ f hf y hy hg C μC _ _ ν hν
  have : μ.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) μ
  let : MeasurableSpace (LeftQuotient C) := borel _
  let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  have : ν.Regular := hν.regular
  let E := kpGoodRegularOrbitalDistribution σ D y hy hg ν
  have he : Distribution.OnConjugacyClass y E := by
    refine ⟨kpGoodRegularOrbitalDistribution_isConjugationInvariant σ D y hy hg ν hν.right_invariant, ?_⟩
    intro u hu
    change orbitalIntegral y ν u = 0
    have hz : twistedOrbitFunction (MonoidHom.id σ.Extension) y (u : σ.Extension → ℂ) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ a => exact hu (a⁻¹ * y * a) (isConj_iff.mpr ⟨a⁻¹, by rw [inv_inv]⟩)
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [hz]
    exact integral_zero _ _
  change E f = 0
  apply he.eq_zero_of_class_integrals μ (goodRegularLocus_hasClassSeparation σ D hr hn) ⟨hg, hy⟩
  intro V hv hsub
  exact hf.integral_eq_zero (hasPowerContraction_localSplitGL F D)
    (LocallyConstant.charFn ℤ hv.clopen).isLocallyConstant (goodRegularLocus_powerLifts σ D hr hn hv hsub)

end Langlands.KazhdanPatterson
