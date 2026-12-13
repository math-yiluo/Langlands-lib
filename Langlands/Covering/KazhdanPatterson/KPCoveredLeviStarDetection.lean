import Langlands.Covering.KazhdanPatterson.KPBlockCoverDetection
import Langlands.Covering.KazhdanPatterson.KPCoverCharacterReduction
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetectionStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons

/-! # Character detection on regular blockwise star lifts -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The character function on a full block cover gives the densities required
for detection, independently of any weighted discriminant estimate. -/
private theorem blockCharacterDensities {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.locallyCompactSpace
    haveI := D.t2Space
    haveI := D.totallyDisconnectedSpace
    ProductDetection.HasCharacterDensitiesOn σ.Extension
      {g | IsRegularSemisimple (projection σ g)} := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.locallyCompactSpace
  have := D.t2Space
  have := D.totallyDisconnectedSpace
  let := borel σ.Extension
  have : BorelSpace σ.Extension := ⟨rfl⟩
  refine ⟨ProductDetection.ae_regular σ D hn, ?_⟩
  intro V _ _ ρ ha hi
  obtain ⟨θ, ht, hv, -⟩ := coverCharacterFunction σ D hn hA ρ ha hi
  exact ⟨θ, (ht Measure.haar).1, (ht Measure.haar).2, hv⟩

set_option maxHeartbeats 800000 in
/-- Every nonzero finite-length genuine smooth Levi module is detected at a
blockwise star lift with all block powers regular semisimple. -/
theorem kpCoveredLeviStarDetection : KPCoveredLeviStarDetectionStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB V hl hv
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hB.trans_le B.length_le) B
  obtain ⟨ha, x, hx, hval⟩ := ProductDetection.exists_levi_value B hn hA (fun i => K (B.size i))
    H c (G r) m hB (D r) (fun i => D (B.size i)) ε V
    (fun i => blockCharacterDensities (G (B.size i)) (D (B.size i)) hn hA) hl hv
  obtain ⟨a, hne, hstar⟩ := hval (kpLeviStar hn K H c B x) rfl
  exact ⟨x, a, hx, hne, ha, hstar⟩

end Langlands.KazhdanPatterson
