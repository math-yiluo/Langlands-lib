import Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesCuspidalComponentProof
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation

/-! # Vanishing of non-Borel cuspidal components for compact-finite Eisenstein jets -/

universe u w

namespace Langlands.KazhdanPatterson

open Langlands.Covering.CentralCover

set_option autoImplicit false

/-- Every regularized Eisenstein jet of a compact-finite section has vanishing cuspidal
components along the non-Borel standard block parabolic subgroups. -/
theorem kpEisensteinJetCuspidalComponentKFinite :
    KPEisensteinJetCuspidalComponentKFiniteStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf hfin
  have hContinuation :=
    kpCoverFrechetContinuationKFiniteReduction.{u, w} coverEisensteinMeromorphicContinuation
  exact kpEisensteinJetCuspidalComponent_of_section_continuation
    kpEisensteinSeriesCuspidalComponent K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp
    (fun ν => Eis ν f) U f hf (fun ν hν => hdom ν hν f hf) (hmer f hf)
    (hContinuation K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf hfin)

end Langlands.KazhdanPatterson
