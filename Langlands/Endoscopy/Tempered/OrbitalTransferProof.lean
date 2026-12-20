import Langlands.Endoscopy.Tempered.OrbitalTransferStatement
import Langlands.Endoscopy.Tempered.CosetTransferProof
import Langlands.Endoscopy.Tempered.OrbitMatchingProof
import Langlands.Endoscopy.Tempered.RegularRayProof

/-! Transfer on a common ray of weighted orbital sums. -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter

/-- Combine transfer on cosets, local matching in the charts and equality of the
regular limits on a common ray. The chart scales may vary independently of the ray. -/
theorem orbitalTransfer : OrbitalTransferStatement := by
  intro F _ _ _ _ ψ G _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ ν _
    Y _ _ _ _ _ _ _ _ _ _ Z _ _ _ _ _ _ _ _ _ _
    β hs hn dY β' hs' hn' dZ I J O _ P _ D D' Δ R A B e e' M rank b b' χ χ' q₀ s
    γ hvol hint hY hZ hgroup hD hD' hpow hnorm hray hslice hslice' t C C' hC hC'
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := IsModuleTopology.isTopologicalAddGroup F Z
  let := compactOpenExhaustion_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Z
  obtain ⟨hex, hFT⟩ := cosetTransfer A B dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn) dZ.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs' hn') γ hvol hint
  refine ⟨hex, ?_, hFT, ?_⟩
  · exact orbitMatching μ ν A B e e' D.dim D'.dim rank t M C C' hY hZ hgroup
      (fun φ U hU => (hC.2 φ U hU).and (hC.1 φ))
      (fun f V hV => (hC'.2 f V hV).and (hC'.1 f))
  intro φ f hmatch
  obtain ⟨hc, hi, hN, hr, hl⟩ := hD
  obtain ⟨hc', hi', hN', hr', hl'⟩ := hD'
  have hA := regularRay (A q₀) D s Δ χ hpow hnorm hc hi hN hr hl hslice φ
  have hB := regularRay (B q₀) D' s (fun _ => 1) χ' hpow hnorm hc' hi' hN' hr' hl' hslice' f
  simp only [one_mul] at hB
  refine tendsto_nhds_unique_of_eventuallyEq hB hA ?_
  filter_upwards [hray] with n hrow
  obtain ⟨q, c, hq, hq'⟩ := hrow
  rw [hq, hq', LinearMap.smul_apply, LinearMap.smul_apply, hmatch q]

end Langlands.Endoscopy.Tempered
