import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.Covering.KazhdanPatterson.KPAllTraceVanishing
import Langlands.Covering.KazhdanPatterson.KPMatrixOrbitalVanishing
import Langlands.Covering.KazhdanPatterson.CoverUniformAdmissibility
import Langlands.Representation.Hecke.CornerMatrixSeparation

/-! # Kazhdan density for the Kazhdan–Patterson covers -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Shimura
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1500000 in
private theorem traceZeroCorner_of_allTraceVanishing
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {s n : ℕ} [NeZero n]
    (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (s + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (s + 1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      KPAllTraceVanishing μ f → HasTraceZeroCorner μ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (s + 1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ f ht
  have : μ.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) μ
  have : μ.IsInvInvariant :=
    HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  have hb (L : CompactOpenLevel σ.Extension) :
      ∃ d : ℕ, SimpleModuleRankBound ℂ (HeckeAlgebra.Corner μ L.openSubgroup L.isCompact) d := by
    obtain ⟨d, hd⟩ := cover_uniformAdmissibility σ D hn L.openSubgroup
    exact ⟨d, LevelCorner.simple_rank_bound μ L.openSubgroup L.isCompact hd⟩
  obtain ⟨L, a, d, he, hs⟩ := LevelCorner.exists_separatingLevel μ hb f
  refine ⟨L, a, d, he, hs, ?_⟩
  intro m _ φ
  apply LevelCorner.matrix_trace_zero μ L.openSubgroup L.isCompact _ φ
  refine LevelCorner.simple_trace_zero μ _ _ _ (cover_isAdmissible_of_isIrreducible σ D hn) ?_
  intro V _ _ ρ ha
  have heq : Character.cornerTestFunction μ L.openSubgroup L.isCompact
      (LevelCorner.toCorner μ L.openSubgroup L.isCompact a) = f := by
    ext x
    exact he x
  rw [heq]
  exact ht V ρ ha

/-- Kazhdan's density theorem for anti-genuine functions on the Kazhdan–Patterson covers. -/
theorem kpKazhdanDensity : KPKazhdanDensityStatement := by
  apply kpKazhdanDensity_of_allTraceOrbital
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ s =>
    intro c hc ψ hψ G D ε
    let := D.topology
    have := D.isTopologicalGroup
    have := LocalFieldTopology.t2Space F
    have := LocalFieldTopology.generalLinear_t2Space F (s + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (s + 1)
    have := D.t2Space
    have := D.locallyCompactSpace
    have := D.totallyDisconnectedSpace
    let : MeasurableSpace G.Extension := borel _
    let : BorelSpace G.Extension := ⟨rfl⟩
    intro μ _ f _ ht
    exact kpGoodRegularOrbitalVanishing_of_traceZeroCorner G D hr hn μ f
      (traceZeroCorner_of_allTraceVanishing G D hn μ f ht)

end Langlands.KazhdanPatterson
