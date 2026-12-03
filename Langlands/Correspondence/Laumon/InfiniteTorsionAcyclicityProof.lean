import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityComparisonProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityFiniteDirectImageProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityRetractProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicitySourceOpenImmersionProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTargetOpenImmersionProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityUniversalHomeomorphismProof
import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs
import Langlands.Correspondence.Laumon.InfiniteTorsionAcyclicityReduction

/-!
# Universal local acyclicity of the torsion Fourier kernel

The local acyclicity at every base change follows from the chart computation and
the transport properties of relative local acyclicity. This is the torsion
assertion in Katz–Laumon, Théorème (2.4.4).
-/

universe u

namespace Langlands.Henniart.Laumon

open Langlands.AlgebraicGeometry

/-- The zero-extended torsion Fourier kernel is universally locally acyclic
relative to projection to the dual projective line. -/
theorem infiniteFourierTorsionAcyclicity : InfiniteFourierTorsionAcyclicityStatement.{u} :=
  infiniteFourierTorsionAcyclicity_of_transport
    locallyAcyclicRetract locallyAcyclicSourceOpenImmersion locallyAcyclicTargetOpenImmersion
    locallyAcyclicFiniteDirectImage locallyAcyclicUniversalHomeomorphism
    locallyAcyclicVanishingCyclesComparison

end Langlands.Henniart.Laumon
