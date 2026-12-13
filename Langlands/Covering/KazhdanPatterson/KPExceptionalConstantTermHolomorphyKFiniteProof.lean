import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermMeromorphyKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalFlatConstantTermHolomorphyKFiniteProof
import Langlands.Covering.GenuineBorelFlatFamilies

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic

universe u

set_option maxHeartbeats 800000 in
/-- For each section finite under the archimedean compact subgroup, the normalized
Borel constant term extends holomorphically on a neighbourhood common to all evaluations. -/
theorem kpExceptionalConstantTermHolomorphyKFinite :
    KPExceptionalConstantTermHolomorphyKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have hMer := kpContinuedConstantTermMeromorphyKFinite.{u}
  have hFlat := kpExceptionalFlatConstantTermHolomorphyKFinite.{u}
  specialize hMer K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  specialize hFlat K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U S hEis hU C hC hCν f hf
  obtain ⟨W, hW, hWg⟩ := hFlat ω l hω hl hexc χ hχ Λ hΛ C hC hCν f hf
  refine ⟨W, hW, fun g => ?_⟩
  obtain ⟨H, hH, hψ⟩ := hWg g
  refine ⟨H, hH, hψ _ U (hMer ω l hω hl Eis U hEis hU f hf g) ?_⟩
  intro ν _ hν
  rw [hEis ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f)]

end Langlands.KazhdanPatterson
