import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityRetractProof
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicitySourceOpenImmersionProof
import Langlands.Correspondence.Laumon.InfiniteChartLisseReductionProof
import Langlands.Correspondence.Laumon.InfiniteChartUnitVanishingProof
import Langlands.Correspondence.Laumon.InfiniteKernelIntegralModelProof
import Langlands.Correspondence.Laumon.InfiniteTorsionAcyclicityProof
import Langlands.Correspondence.Laumon.NearbyCyclesLocalAcyclicityProof

/-!
# Vanishing of the Fourier kernel cycles over the lisse locus

The torsion local acyclicity theorem and the étale origin of the reduction of
the integral kernel give vanishing for the constant input. Tensoring by the
input over its lisse locus gives the general statement.
-/

noncomputable section

universe u

open Langlands.AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- The vanishing cycles of the constant-input Fourier kernel at infinity are zero
on the source affine part of the special fibre. -/
theorem infiniteFourierUnitVanishing : InfiniteFourierUnitVanishingStatement.{u} :=
  infiniteFourierUnitVanishing_of_torsion locallyAcyclicRetract locallyAcyclicSourceOpenImmersion
    infiniteFourierTorsionAcyclicity locallyAcyclicNearbyVanishing infiniteKernelIntegralModel

/-- The vanishing cycles of the Fourier kernel at infinity vanish on the lisse locus
of the input. -/
theorem infiniteFourierLisseVanishing : InfiniteFourierLisseVanishingStatement.{u} :=
  infiniteFourierLisseVanishingReduction infiniteFourierUnitVanishing

end Langlands.Henniart.Laumon
