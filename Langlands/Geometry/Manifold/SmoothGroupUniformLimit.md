# Locally uniform limits of invariant derivatives

The theorem treats a family of smooth functions equipped with an index transition for differentiation in each invariant direction. It assumes locally uniform convergence of all members of the family. The coordinate derivative expansion and `invariantCoordinateDerivative` give locally uniform convergence of ordinary derivatives on every chart. Passing to the limit there and inducting on the differentiability order proves smoothness of the limit functions.

The theorem `contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives`
works on an open subset of the group. In each chart the proof restricts
the coordinate domain to the preimage of this open subset, so the
coordinate estimates and all differentiability statements use
the assumed local smoothness and convergence there. The global
theorem is the case of the whole group.

The proof recovers every limiting invariant derivative by pulling back through the chart at the identity and then translating to the desired point. The derivative of the inverse chart at its base point identifies the model direction with the original tangent direction. This is a derived smoothness criterion for limits in the uniform moderate growth topology.
