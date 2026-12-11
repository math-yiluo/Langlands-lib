# Conjugation of the identity component by compact representatives

`identityComponentAdjoint` uses the common Lie algebra of a real reductive
group and its identity component to restrict the ambient adjoint action.
`exp_identityComponentAdjoint` identifies the resulting action on
exponentials with group conjugation. A maximal compact element also induces
the automorphism `identityComponentCompactConj` of the maximal compact
subgroup of the identity component.

`exists_equivalent_conjNormal_of_maximalCompact` uses the Cartan decomposition
to choose a compact element in the given component. The ambient element
differs from that representative by left multiplication by an element of
the identity component. The inducing action of this element intertwines
the two conjugate representations, and the action of its inverse gives
the inverse intertwiner.
