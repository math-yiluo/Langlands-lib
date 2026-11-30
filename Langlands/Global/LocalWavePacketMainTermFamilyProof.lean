import Langlands.Global.LocalWavePacketMainTermWallReduction
import Langlands.Global.LocalWavePacketMainTermOriginReduction
import Langlands.Global.AdelicStandardIntertwiningWallShiftProof
import Langlands.Global.AdelicIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.AdelicIntertwiningWeakContinuationProof
import Langlands.Global.AdelicIntertwiningCocycleReduction
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction
import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicIntertwiningConvergentAdjunctionProof
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicPositiveChamberProof
import Langlands.Global.AdelicIntertwiningRootFactorizationReduction
import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicIntertwiningElementaryChainProof
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionReduction
import Langlands.Global.AdelicIntertwiningRegularSquareIntegrableReduction
import Langlands.Global.AdelicIntertwiningAutomorphyProof

/-!
# The `(G, M)`-family relations of the main terms in Lapid's §8

This module proves `WavePacketMainTermFamilyStatement`. Clause 1 (invariance under elements fixing
a wall) is `wavePacketMainTermWallReduction` and clause 2 (the value at the origin) is
`wavePacketMainTermOriginReduction`. Their premises (meromorphic continuation, cocycle relation,
unitarity on the imaginary axis, per-vector expansions and the wall shift) are proved below from
Library theorems, in universe `0`.
-/

namespace Langlands.Global

namespace MainTermFamily

/-- Meromorphic continuation of the intertwining operators `M(w, λ)` (universe `0`). -/
theorem intertwiningMeromorphicContinuation₀ :
    IntertwiningMeromorphicContinuationStatement.{0} :=
  intertwiningMeromorphicContinuationReduction intertwiningFiniteSpan
    intertwiningWeakMeromorphicContinuation

/-- The cocycle relation `M(w'w, λ) = M(w', wλ) ∘ M(w, λ)` (universe `0`). -/
theorem intertwiningCocycle₀ : IntertwiningCocycleStatement.{0} :=
  intertwiningCocycle_of_inputs eisensteinFunctionalEquation intertwiningMeromorphicContinuation₀
    eisensteinPointwiseContinuation eisensteinGenericInjectivity

/-- Holomorphy and unitarity of `M(w, λ)` on the imaginary axis. -/
theorem intertwiningImaginaryUnitarity : IntertwiningImaginaryUnitarityStatement :=
  intertwiningImaginaryUnitarity_of_inputs
    (intertwiningImaginaryIsometry_of_inputs
      (intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
        intertwiningReflectedRegionAgreement)
      intertwiningCocycle₀ intertwiningMeromorphicContinuation₀)
    inducedInnerProductGram
    (intertwiningRootHyperplane_of_continuation positiveChamberNonempty
      (intertwiningRootFactorizationReduction
        (intertwiningRootFactorization_of_inputs intertwiningMeromorphicContinuation₀
          intertwiningCocycle₀ intertwiningStandardization intertwiningElementaryChain)))

/-- Per-vector meromorphic expansions of `M(w, λ)` on square-integrable automorphic forms. -/
theorem intertwiningSquareIntegrableExpansion : IntertwiningSquareIntegrableExpansionStatement :=
  intertwiningSquareIntegrableExpansionReduction
    (intertwiningRegularSquareIntegrable_of_automorphy intertwiningUniformAutomorphy)
    intertwiningMeromorphicContinuation₀ intertwiningImaginaryUnitarity

end MainTermFamily

open MainTermFamily in
/-- **The `(G, M)`-family relations of the inner products in Lapid's main term**
(Lapid 2011, §8, p.328). -/
theorem wavePacketMainTermFamily : WavePacketMainTermFamilyStatement := by
  intro F _ _ G _ _ _ T i _ ν hG hi hν K hKmax hK D N d rho hsmooth hcalc hρ π hπ μM hμM J J' π'
    hπ' μM' _ hμM' k q v b hv hb k' q' v' b' hv' hb' Ω _ w cw hw mψ ψ coeff DM hψ hcoeff hexp ΩS _
    wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS' _ wS' cwS' hwS' mS' ψS' coeffS' DMS' hψS'
    hcoeffS' hexpS'
  exact ⟨wavePacketMainTermWallReduction intertwiningSquareIntegrableExpansion intertwiningCocycle₀
      intertwiningImaginaryUnitarity standardIntertwiningWallShift F G T i ν hG hi hν K hKmax hK D
      rho hsmooth hcalc hρ π hπ μM hμM J J' π' hπ' μM' hμM' k q v b hv hb k' q' v' b' hv' hb' Ω w
      cw hw mψ ψ coeff DM hψ hcoeff hexp ΩS wS cwS hwS mS ψS coeffS DMS hψS hcoeffS hexpS ΩS' wS'
      cwS' hwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hexpS',
    wavePacketMainTermOriginReduction intertwiningSquareIntegrableExpansion F G T i ν hG hi hν K
      hKmax hK D rho hsmooth hcalc hρ π hπ μM hμM J J' π' hπ' μM' hμM' k q v b hv hb k' q' v' b'
      hv' hb' Ω w cw hw mψ ψ coeff DM hψ hcoeff hexp ΩS wS cwS hwS mS ψS coeffS DMS hψS hcoeffS
      hexpS ΩS' wS' cwS' hwS' mS' ψS' coeffS' DMS' hψS' hcoeffS' hexpS'⟩

end Langlands.Global
