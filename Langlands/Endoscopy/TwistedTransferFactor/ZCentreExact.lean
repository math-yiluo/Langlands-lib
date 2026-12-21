import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLattice
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusStatement

/-! # The dual centres and the torus kernel of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u

namespace CentreLattice

/-- The map on fundamental groups induced by the kernel inclusion. -/
abbrev inclusion {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
    {H : GroupScheme (Spec (CommRingCat.of F))} (z : ZExtension H) :=
  fundamentalGroupMap F E z.Z.toGrp z.H
    z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
    z.isZExtension.source_reductive z.i

end CentreLattice

open CentreLattice

/-- Topological exactness of the sequence of complex diagonalizable groups obtained
from the fundamental groups of a z-extension by duality. -/
def ZCentreExactStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H),
    letI := evaluationTopology (fundamentalGroup F H E z.isZExtension.target_reductive)
    letI := evaluationTopology (fundamentalGroup F z.H E z.isZExtension.source_reductive)
    letI := evaluationTopology (fundamentalGroup F z.Z.toGrp E
      z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting)
    IsClosedEmbedding (pull (projection E z)) ∧
      (pull (projection E z)).range = (pull (inclusion E z)).ker ∧
      IsOpenMap (pull (inclusion E z)) ∧ IsQuotientMap (pull (inclusion E z))

end Langlands.Endoscopy.TwistedTransferFactor
