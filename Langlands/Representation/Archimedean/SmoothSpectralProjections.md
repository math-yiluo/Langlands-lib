# Spectral projections in the derivative topology on smooth vectors

The construction `DerivativeSmoothVectors.commutingOperator` restricts a bounded equivariant operator to the smooth vectors of a real Lie group representation. Composing the smooth orbit maps with the operator proves that it preserves smoothness. The chain rule and the commutation relation show that every word of real Lie derivatives commutes with the operator.

For a unitary Hilbert sum of invariant subspaces, the orthogonal projections commute with the representation. `DerivativeSmoothVectors.hasSum_smoothOrthogonalProjection` shows that their finite sums converge in the topology of the smooth vectors. In each derivative coordinate this is the Hilbert sum expansion of the derivative of the given vector.

This proves the smooth projection convergence used in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, Lemma VII.3.3, printed p. 144, for the Library's word-derivative topology.
