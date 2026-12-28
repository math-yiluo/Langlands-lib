# Opposite Jacquet coordinates from the inducing equivalence

The geometric lemma works with representations of the rational points of a Levi scheme. The selected standard module calculation for AGIKMS, Theorem 6.5.1 (p. 114), works with the literal Levi subgroup of the ambient group. This internal comparison relates these models for the composite of normalized induction and opposite Jacquet restriction.

`leviChart` combines the closed-immersion identification with the given equality of the Levi image and the prescribed subgroup. `jacquetChart` uses the given inducing equivalence in those coordinates. After identifying the parabolic subgroup, Levi and radical, the normalized induction functor carries that equivalence to the induced modules. The Levi embeddings for the opposite pair have equal composites into the ambient group. Thus the comparison on the Jacquet modules is the identity on the underlying coinvariants after the two Levi images and opposite radicals are identified. The two actions agree because the Levi coordinates represent the same ambient element. Applying opposite Jacquet restriction to the induced equivalence finishes the construction.

This requires the equalities of the indicated point subgroups, the decompositions, closedness and the inducing equivalence. There is no input equivalence of Jacquet modules. The proof does not calculate their constituents.
