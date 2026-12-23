# An oriented class partition for a connected compact Cartan

Assume `IsConnectedRealPoints`, a compact Cartan with a positive system, and topological connectedness of the Cartan subgroup. The real group may have several components. Use a Haar measure on the norm-one subgroup.

`DiscreteOccurrence.equivalent_of_connectedCartan` starts with a common genuine character occurring in two representations. The common base in `DiscreteOccurrence.basedFormula` makes their regular Cartan characters proportional. The compact Cartan forces the split Lie algebra to vanish and the norm-one subgroup to be the full group. Thus the same test functions work with the trivial split character. Apply `DiscreteTerm.equivalent_of_proportional` from `ProductRealComponentModel`. Together with equivalence invariance this shows that for two discrete series with the prescribed split character, if the first has an occurrence, equality of supports is equivalent to equivalence of the representations.

Apply this criterion to representatives of `Frame.OrientedClasses`. It makes the surjection `classSupport` injective, giving `classSupportEquivOfConnectedCartan`. For a frame with linearly independent forms and an orthogonal section of degree $2(m+1)$ matching a discrete real sum, use this bijection in `orientedPartition` to obtain `classPartition`.

The first coordinate of an exponent is the class whose support contains the lifted weight. Indeed, `orientedSupportEquiv` retains this membership and the two directions of the support bijection cancel. Since supports are disjoint or equal and each is a free transitive real Weyl orbit, two first coordinates agree exactly when a unique real Weyl element carries the first lifted weight to the second by precomposition. Taking cardinalities yields

$$
\#\{\text{oriented family classes}\}\cdot |W_{\mathbb R}|=(m+1)!\,2^m.
$$

This describes the family defined by discrete occurrence. It leaves open the identification with a normalized packet.
