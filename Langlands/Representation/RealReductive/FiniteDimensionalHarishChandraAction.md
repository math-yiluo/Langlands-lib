# Finite-dimensional action and Lie algebra cyclicity

The Harish-Chandra space of a finite-dimensional Hilbert representation is the
whole space. `finiteDimensionalHarishChandraEquiv` is the inclusion as a linear
equivalence. `finiteDimensionalLieDerivative` transports the action of
\(1\otimes X\) through this equivalence for a real Lie algebra element \(X\).

`finiteDimensionalAction_exp` identifies the action of \(\exp X\) with the
operator exponential of the transported derivative. Evaluations on a finite
basis establish continuity in the space of operators. The theorem on
continuous one-parameter homomorphisms then gives an operator generator.
Differentiating its action on each vector at zero identifies that generator
with the Harish-Chandra derivative.

`finiteDimensionalCyclicLieSubmodule_eq_top` shows that every nonzero vector
generates the Harish-Chandra space of an irreducible representation of a
connected group. The Lie cyclic submodule is finite-dimensional, hence closed.
It is stable under every operator exponential by the convergent power series.
The group exponentials generate a subgroup containing the identity component,
so connectedness gives invariance under the whole group. Irreducibility then
forces the cyclic submodule to be the whole space.
