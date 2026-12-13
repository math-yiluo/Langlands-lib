import Langlands.Covering.KazhdanPatterson.KPBlockCoverDetection
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetectionReductionStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons

/-! # Detection on blockwise star lifts from local integrability -/

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 800000 in
/-- Local integrability of irreducible admissible characters of the individual
covers implies character detection on regular blockwise star lifts. -/
theorem kpCoveredLeviStarDetection_of_localIntegrability :
    KPCoveredLeviStarDetectionReductionStatement := by
  intro h F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB V hl hv
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hB.trans_le B.length_le) B
  obtain ⟨ha, x, hx, hval⟩ := ProductDetection.exists_levi_value B hn hA (fun i => K (B.size i))
    H c (G r) m hB (D r) (fun i => D (B.size i)) ε V
    (fun i => ProductDetection.densities h hζ hn hA H hH (B.positive i) c (hc (B.size i))
      (ψ (B.size i)) (hψ (B.size i)) (D (B.size i))) hl hv
  obtain ⟨a, hne, hstar⟩ := hval (kpLeviStar hn K H c B x) rfl
  exact ⟨x, a, hx, hne, ha, hstar⟩

end Langlands.KazhdanPatterson
