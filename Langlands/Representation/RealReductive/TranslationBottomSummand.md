# Translation by the irreducible bottom summand

Let $X$ be a $(\mathfrak g_{\mathbb C},K)$-module for a connected group
of inner type and let $F$ be a finite-dimensional such module. Fix a
compact Cartan and positive system. Suppose the center acts on $X$ by the
character of $λ+μ$, with $λ$ imaginary dominant. If $F$ has a bottom
vector of weight $-μ$ in the sense of `IsCompactCartanBottomVector`, then
translation to the generalized block of $λ$ by the cyclic submodule of
that vector is equivalent to translation by $F$. The cyclic submodule is
irreducible and has the same bottom line.

The constructions and proof derive from `HarishChandraTranslationExactness`,
`JacquetTranslationCompact` and `CompactCartanBottomFactor`.

1. `translationFactorMap` restricts the tensor product of the identity
   and an intertwiner on the second factor to the indicated generalized
   central blocks. Both the compact action and the Lie algebra action
   commute with this map. For complementary invariant subspaces the two
   projections induce such maps. When the complementary translation is
   zero, the inclusion of the first summand is surjective on the block by
   the projection formula. It is injective by flatness over the field.
   This proves `translation_equivalent_of_compl_eq_bot` without assuming
   connectedness or admissibility.
2. `cyclicStable` equips the cyclic Lie span in a finite-dimensional
   module with its joint stability. Here connectedness permits passage
   from the Lie action to the compact action. For a bottom vector the
   span is nonzero. Mapping any jointly stable submodule into $F$ proves
   irreducibility by `cyclicLieSubmodule_simple_of_weightLine`. Restriction
   of the weight spaces gives `bottomVector_cyclicStable`.
3. For `translation_equivalent_cyclicStable_of_bottom`, take a Lie-invariant
   complement and use connectedness again to see that it is jointly
   invariant. Its translation vanishes by
   `generalizedEigenspace_eq_bot_of_disjoint_bottom`. The equivalence
   comes from inclusion of the cyclic span as in step 1.
