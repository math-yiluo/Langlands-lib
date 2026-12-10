import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationReduction
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleExhaustion
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleExhaustion
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleUniqueness
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationProof
import Langlands.Covering.KazhdanPatterson.KPProductConstituentFactorsProof
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPTwoSegmentProductProof
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductIrreducibilityProof

/-! # Genuine multisegment classification for Kazhdan–Patterson covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u

set_option maxHeartbeats 2500000 in
/-- The classification follows from the two-segment product formulas and
irreducibility of products of pairwise weakly unlinked segments. -/
theorem kpMultisegmentClassification_of_twoSegmentProduct_of_unlinked
    (htwo : KPTwoSegmentProductStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u}) :
    KPMultisegmentClassificationStatement.{u} := by
  have hS := kpSegmentSocleHead.{u}
  have hassoc := kpProductAssociativity.{u}
  have hone := kpOneBlockProduct.{u}
  have hcomm := kpIrreducibleProductCommutation.{u}
  have hfac := kpProductConstituentFactors.{u}
  have hmult := kpProductMultiplicityOne.{u}
  refine kpMultisegmentClassificationStatement_of_remainder hS hassoc hone hcomm htwo ?_
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ D ε r hr
  have hZ := kpMultisegmentSocleMultiplicityOneAtRank_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hunl hmult hr
  have hL := kpMultisegmentCosocleMultiplicityOneAtRank_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hunl hmult hr
  have huZ := kpZelevinskySocleDeterminesWeakClass_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hr
  have huL := kpLanglandsHeadDeterminesWeakClass_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hr
  have heZ := kpZelevinskySocleExhausts_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hfac hunl hmult hr
  have heL := kpLanglandsHeadExhausts_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε hS hassoc hone hcomm htwo hfac hunl hmult hr
  exact ⟨fun d ω hd => ⟨hZ d ω hd, hL d ω hd⟩, huZ, huL, heZ, heL⟩

/-- The genuine multisegment classification for the Hilbert-pairing family of
Kazhdan–Patterson covers (Kaplan–Lapid–Zou, Theorem 7.5). -/
theorem kpMultisegmentClassification : KPMultisegmentClassificationStatement.{u} :=
  kpMultisegmentClassification_of_twoSegmentProduct_of_unlinked
    kpTwoSegmentProduct kpUnlinkedProductIrreducibility

end Langlands.KazhdanPatterson
