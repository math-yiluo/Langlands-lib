import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteAssembly
import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteSectionsProof
import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteCocycleProof

universe u

namespace Langlands.KazhdanPatterson

/-- Meromorphic continuation and the two functional equations on archimedean
compact-finite sections of the Kazhdan–Patterson cover. -/
theorem kpEisensteinContinuationKFinite :
    KPEisensteinContinuationKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  obtain ⟨hE, hM, hFE, -⟩ :=
    kpCoverKFiniteSections K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ
  have hC := kpCoverKFiniteIntertwiningCocycle K n hζ r c hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε μ hε hμ
  simp only [WeilHilbertSymbol.KPCoverKFiniteIntertwiningCocycle,
    mem_kpArchimedeanFiniteEisensteinSections] at hC
  refine kpEisensteinContinuationKFiniteProperties_of_continuations _ c hOpen hπ _ _ _ ε μ hμ
    (fun ω l hω hl => ?_) hM hFE hC
  obtain ⟨Eis, U, h⟩ := hE ω l hω hl
  exact ⟨Eis, U, fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩⟩

end Langlands.KazhdanPatterson
