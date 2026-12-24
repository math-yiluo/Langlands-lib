import Langlands.Stabilization.Elliptic.DualIsomorphismRealizationReduction
import Langlands.Stabilization.Elliptic.DualRealization.Assembly

/-! # Proof of the reduction of the realization of matrix L-group isomorphisms -/

namespace Langlands.Stabilization.Elliptic

/-- The conjugacy of maximal matrix tori and the realization of based Galois-equivariant
root-datum isomorphisms by isomorphisms of quasi-split groups imply the realization of
isomorphisms of matrix L-groups by isomorphisms of quasi-split groups. -/
theorem dualIsomorphismRealizationReduction : DualIsomorphismRealizationReductionStatement :=
  fun h1 h2 => DualRealization.dualIsomorphismRealization_of_statements h1 h2

end Langlands.Stabilization.Elliptic
