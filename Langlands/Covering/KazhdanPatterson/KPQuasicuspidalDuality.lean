import Langlands.Covering.KazhdanPatterson.KPCoverIwahoriContraction
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Jacquet.IwahoriStablePairingAdmits
import Langlands.Representation.Jacquet.StablePairingVanishing

/-! # Smooth duality preserves quasicuspidality on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth dual of an admissible quasicuspidal representation of the cover is
quasicuspidal. The opposite Jacquet quotient of the original representation
vanishes by block reversal, then the stable pairing gives upper Jacquet vanishing
for the smooth dual. -/
theorem IsKPQuasicuspidal.contragredient :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, v} ℂ σ.Extension,
      A.IsAdmissible → IsKPQuasicuspidal σ D hn A.representation →
        IsKPQuasicuspidal σ D hn A.contragredient.representation := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro A hA hQ B hB
  let T := kpParabolicTriple σ D hn B
  let Tb := kpOppositeParabolicTriple σ D hn B
  have hMO : T.M ≤ Subgroup.normalizer Tb.U := Tb.normalizes
  obtain ⟨g, hcomm, hbasis⟩ := kpCover_hasOppositeIwahoriContractionBasis σ D hn B
  let E := Jacquet.stablePairingDataOfIwahoriContractions T.U T.M Tb.U T.normalizes hMO g hcomm hbasis
  have hE := E.admits_of_iwahoriContractions A.representation hA
    (fun _ h => h.2.1) (fun _ h => h.2.2)
  apply (Jacquet.StablePairingData.upper_subsingleton_iff_opposite hE).mpr
  obtain ⟨w, hw⟩ := projection_surjective σ (B.reverseMatrix F)
  change Subsingleton (Jacquet.Coinvariants A.representation Tb.U)
  rw [← kpOppositeRadical_eq_map_reverse σ D hn B w hw]
  exact (Jacquet.coinvariants_conj_subsingleton_iff A.representation
    (kpParabolicTriple σ D hn B.reverse).U w).mpr
      (hQ B.reverse ((B.reverse_parabolic_ne_top_iff F).mpr hB))

end Langlands.KazhdanPatterson
