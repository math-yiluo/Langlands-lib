# Recognition by induction from the identity component

Let $H$ be the identity component of $G$. Assume `IsConnectedRealPoints`, a compact Cartan subalgebra and topological connectedness of the corresponding Cartan subgroup of the norm-one group. The Cartan subgroup is inhabited, so `PreconnectedSpace` suffices. The real group itself may have several components.

`HasComponentModel` means that the representation of $G$ is isometrically equivalent to the finite-index induction of a specified representation of $H$. The proof that a discrete series summand gives this model has three steps.

1. A stabilizer of a regular parameter centralizes the Cartan pointwise by `fixesCartanParameter_iff_of_regular`. The norm-one subgroup is all of $G$ under the hypotheses. The stabilizing element therefore lies in the continuous image of the connected Cartan subgroup in $G$. This image contains the identity and lies in $H$.
2. For `ComponentSummand.disjoint`, choose a regular parameter of the summand on the Cartan of $H$ by connected discrete series parametrization. Transport the form back to the ambient Cartan. The stabilizer calculation and `intertwiner_eq_zero_of_fixesCartanParameter_mem` rule out nonzero bounded intertwiners with conjugates by elements outside $H$.
3. In `ComponentSummand.model`, the isometric embedding into a unitary representation gives unitarity of the constituent. Disjointness makes its finite-index induction irreducible by `isTopologicallyIrreducible_finiteIndexInducedAction`. Finite-index Frobenius reciprocity in `exists_equiv_finiteIndexInducedAction_of_embedding` now gives an isometric equivalence for any irreducible unitary ambient representation containing this constituent.

For `DiscreteTerm.equivalent_of_proportional`, proportional ordinary regular characters on the Cartan give a common component summand by `DiscreteTerm.common_summand`. Both representations have the same induced model, so composing the two equivalences in opposite directions gives the required intertwiner.
