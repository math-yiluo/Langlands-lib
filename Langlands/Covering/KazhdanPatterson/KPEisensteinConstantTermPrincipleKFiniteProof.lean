import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPBorelConstantTermFiniteSum

/-! # The constant term principle for compact-finite sections -/

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.Meromorphic

attribute [local instance] trivialCoefficientAction

universe u w

/-- The non-Borel cuspidal components of each jet vanish, so Borel detection applies to
any finite linear combination of the jets. -/
theorem kpEisensteinConstantTermDetectionKFinite :
    KPEisensteinConstantTermDetectionKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U S hdom hmer f hf
    W d G hWo hd hGd hGE hGsm
  let := D.adelicTopology
  intro ν hν e N b
  refine kpBorelConstantTermFiniteSumDetection K n r A D hOpen hπ hA σ hσ ε
    (fun i => lineJet G ν e i) N b (hGsm ν hν e) ?_
  refine kpEisensteinJetCuspidalComponent_of_section_continuation
    kpEisensteinSeriesCuspidalComponent K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp
    (fun μ => Eis μ f) U f hf.1 (fun μ hμ => hdom μ hμ f hf) (hmer f hf) ?_
    W d G hWo hd hGd hGE hGsm ν hν e
  exact isKPFrechetMeromorphic_of_compactFiniteSection K n r A D c hOpen hπ hA σ hσ ε ω l
    hchar hexp f hf.1 hf.2 (fun μ => Eis μ f) U (fun μ hμ => hdom μ hμ f hf) (hmer f hf)

/-- The constant term principle on the compact-finite section domain. -/
theorem kpEisensteinConstantTermPrincipleKFinite :
    KPEisensteinConstantTermPrincipleKFiniteStatement.{u, w} :=
  kpEisensteinConstantTermPrincipleKFinite_of_inputs
    kpEisensteinLocalRegularizationKFinite kpEisensteinConstantTermDetectionKFinite

end Langlands.KazhdanPatterson
