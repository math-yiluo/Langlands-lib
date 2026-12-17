# The smooth fixed Weil group on the split quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, pp. 32–33,
forms the Weil restriction $\Pi$ of the torus over the cameral cover
and its closed fixed subgroup $J^1$ for the simultaneous Weyl action.
Lemma 2.4.1 gives smoothness and commutativity of $J^1$.

`Cameral.FixedModel` records both smooth affine commutative group schemes
over $\operatorname{Spec} R$ for $R=k[\mathfrak t]^W$, their closed
inclusion and the identifications on affine points. On an $R$-algebra
$A$, the points of $\Pi$ are homomorphisms from the character lattice to
the units of $k[\mathfrak t]\otimes_R A$. The inclusion is identified by
`incl_app` with the inclusion of equivariant homomorphisms.

`Cameral.fixedModel` constructs such a model for finite reduced based
root data on finite free lattices in good characteristic. It obtains a
finite basis of the cover from `toralCoverFree`, giving module finiteness
and projectivity. `weylOrderUnit` gives finiteness of the group and an
inverse to its order over the field, which maps to an inverse over $R$.
Applying `GroupScheme.FixedWeil.representation` to `toralInvariantAction`
and `Local.characterAction` now gives all the data at once. The definition
chooses one such realization.
