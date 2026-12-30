import Langlands.Endoscopy.Nonstandard.UnitTransferAllMeasures
import Langlands.Endoscopy.Nonstandard.NgoFullLeviAllMeasuresProof
import Langlands.Endoscopy.Nonstandard.FullLeviTransferAllMeasuresProof
import Langlands.Endoscopy.Nonstandard.UnitRealizationProof
import Langlands.Endoscopy.Nonstandard.UnitApplication
import Langlands.Endoscopy.Nonstandard.NonstandardUnitAssemblyProof
import Langlands.Endoscopy.Nonstandard.TripleConvergesProof
import Langlands.Endoscopy.Nonstandard.TripleFamiliesReductionProof
import Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof
import Langlands.Endoscopy.Nonstandard.OrbitMeasuresReductionProof
import Langlands.Endoscopy.Nonstandard.ReductiveDescentProof
import Langlands.Endoscopy.LieKernel.ToralRepsProof
import Langlands.Endoscopy.LieKernel.CartanExponentialProof

/-! # Stable sums and the nonstandard unit identity -/

namespace Langlands.Endoscopy.Nonstandard

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Transfer the Laurent identity over the residue field to the families realizing
the two hyperspecial stable sums, keeping the bound from the realization. -/
theorem nonstandardUnitReduction : NonstandardUnitReductionStatement := by
  intro hNgo hFacet n
  obtain ⟨N, realize⟩ := PrescribedDiagrams.unitRealization n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  obtain ⟨h2, hgood, hlat, hres, Γ, _, _, ρ, M, π, V, _, _, _, e, U, W, hfirst, hsecond,
    hΓ, hU, hW, he, toSums⟩ :=
    realize T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  have hLaurent := PrescribedDiagrams.AllMeasures.ngoFullLevi hNgo M hfirst hsecond
    (LocalField.ResidueField F) hres
  apply toSums
  exact PrescribedDiagrams.AllMeasures.fullLeviTransfer n M (LocalField.ResidueField F) π
    hfirst hsecond rfl hA hB h2 hgood hlat hΓ hFacet hLaurent U W hU hW he

/-- Existence of matched families and convergence of the orbital integrals
give the full matching of the hyperspecial indicators with the same bound. -/
theorem nonstandardUnitApplication : NonstandardUnitApplicationStatement :=
  fun hNgo hFacet =>
    nonstandardUnitAssembly (nonstandardUnitReduction hNgo hFacet)
      (tripleFamiliesReduction LieKernel.toralReps
        (orbitMeasuresReduction LieKernel.toralReps LieKernel.cartanExponentialExists
          reductiveDescent)
        identifiedCentralizers)
      stableFamilyConverges

end Langlands.Endoscopy.Nonstandard
