# The discrete-series character formula under an equivalence of linear realizations

Let \(e:G\to H\) be a topological group isomorphism identifying two realizations in the
same real algebra. The isomorphism identifies the subgroups \(^{0}G\) and \(^{0}H\) by
pullback of continuous real characters, and preserves regularity by invariance of the
Weyl discriminant. It identifies the normalizers of corresponding compact Cartan subgroups in
the identity components. It also intertwines their conjugation actions on the Cartan
subgroups, so the normalizer equivalence descends to the compact Weyl quotients.

`isDiscreteSeriesCharacterFormula_toUnitsEquiv` transports the formula in
`IsDiscreteSeriesCharacterFormula` for a compact Cartan subalgebra and an isomorphism
preserving the realization and dagger. Its proof transports each character on the compact
Cartan subgroup by composition with the inverse isomorphism. The Lie algebra equivalence
conjugates the restricted adjoint maps, preserving their determinants and transporting the
Weyl action on linear forms. It intertwines the complex adjoint actions on the negative root
spaces, so it transports the root characters as well. The sign is preserved because the
dagger identifies the dimensions of the two \(\mathfrak p\) spaces and each compact Cartan
forces the central split Lie subspace to vanish. Reindexing the finite product over positive
roots and the finite sum over the Weyl group gives the formula at corresponding regular
elements.

This is a change-of-realization consequence of the formula stated in
`DiscreteSeriesParameter`, which uses Harish-Chandra, *Discrete Series for Semisimple
Lie Groups II* (1966), Theorem 16, printed p. 96, and Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 12.7, printed p. 436.
