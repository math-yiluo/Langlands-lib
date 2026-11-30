import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.LocalWavePacketMainTermLimitIntertwiningReduction
import Langlands.Global.AdelicStandardIntertwiningWallShiftProof
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.AdelicIntertwiningWeakContinuationProof
import Langlands.Global.AdelicIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningAutomorphyProof
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicIntertwiningCocycleReduction
import Langlands.Global.AdelicIntertwiningConvergentAdjunctionProof
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicPositiveChamberProof
import Langlands.Global.AdelicIntertwiningRootFactorizationReduction
import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicIntertwiningElementaryChainProof
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Global.AdelicIntertwiningRegularSquareIntegrableReduction
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionReduction

/-! # Lapid's limit of the integrated main terms (§8, p.328)

This module proves `WavePacketMainTermLimitStatement` without hypotheses. The reduction
`wavePacketMainTermLimitIntertwiningReduction` derives it from four statements on intertwining
operators. The wall-shift invariance is `standardIntertwiningWallShift`; the other three inputs
follow from the results below.

* `intertwiningMeromorphicContinuation`: the meromorphic continuation of intertwining operators
  with finite expansions (Bernstein–Lapid, Theorem 2.3 (3)), from the finite span of regular
  values and the continuation in the topology of pointwise convergence;
* `intertwiningCocycle`: the cocycle relation (Bernstein–Lapid, Theorem 2.3 (5));
* `intertwiningImaginaryUnitarity`: holomorphy and unitarity on the imaginary axis
  (Mœglin–Waldspurger IV.3.12; Lapid 2011, p.312);
* `intertwiningSquareIntegrableExpansion`: finite expansions of intertwining operators applied to
  square-integrable forms in square-integrable forms (Lapid 2011, §2, p.312). -/

universe u

namespace Langlands.Global

/-- **Holomorphy and unitarity of intertwining operators on the imaginary axis**
(Mœglin–Waldspurger IV.3.12): `intertwiningImaginaryUnitarity_of_inputs` applied to

* the isometry at imaginary points of holomorphy, from the adjunction of the continued operators,
  the cocycle relation and the meromorphic continuation (`intertwiningImaginaryIsometry_of_inputs`);
* the Gram positivity of the induced inner product, `inducedInnerProductGram`;
* the root-hyperplane singularities, from the nonempty positive chamber and the root
  factorization of the continued operators (`intertwiningRootHyperplane_of_continuation`,
  `intertwiningRootFactorizationReduction`, `intertwiningRootFactorization_of_inputs`). -/
theorem intertwiningImaginaryUnitarity : IntertwiningImaginaryUnitarityStatement :=
  intertwiningImaginaryUnitarity_of_inputs
    (intertwiningImaginaryIsometry_of_inputs
      (intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
        intertwiningReflectedRegionAgreement)
      intertwiningCocycle intertwiningMeromorphicContinuation)
    inducedInnerProductGram
    (intertwiningRootHyperplane_of_continuation positiveChamberNonempty
      (intertwiningRootFactorizationReduction
        (intertwiningRootFactorization_of_inputs intertwiningMeromorphicContinuation
          intertwiningCocycle intertwiningStandardization intertwiningElementaryChain)))

/-- **Finite square-integrable expansions of intertwining operators** (Lapid 2011, §2, p.312):
`intertwiningSquareIntegrableExpansionReduction` applied to the square integrability of the
regular values (`intertwiningRegularSquareIntegrable_of_automorphy` with
`intertwiningUniformAutomorphy`), the meromorphic continuation and the unitarity on the imaginary
axis. -/
theorem intertwiningSquareIntegrableExpansion : IntertwiningSquareIntegrableExpansionStatement :=
  intertwiningSquareIntegrableExpansionReduction
    (intertwiningRegularSquareIntegrable_of_automorphy intertwiningUniformAutomorphy)
    intertwiningMeromorphicContinuation intertwiningImaginaryUnitarity

/-- **Lapid's limit of the integrated main terms** (Lapid 2011, §8, p.328): the integral (18) of
the main terms of formula (2) tends, along `T = j • v₀`, to the right side of formula (4).
`wavePacketMainTermLimitIntertwiningReduction` applied to the continuation, cocycle, imaginary unitarity and
square-integrable expansion results, together with `standardIntertwiningWallShift`. -/
theorem wavePacketMainTermLimit : WavePacketMainTermLimitStatement :=
  wavePacketMainTermLimitIntertwiningReduction intertwiningSquareIntegrableExpansion
    intertwiningCocycle intertwiningImaginaryUnitarity standardIntertwiningWallShift

end Langlands.Global
