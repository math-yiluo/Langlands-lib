# Sampling a level Hecke operator

Fix a subgroup $K$ of a group $G$ and a finite-index subgroup $J$ of $K$.
`cosetSample` averages a function $T$ on representatives of $K/J$ translated
on the left by a given group element. `levelSample` sums these averages
over the support of an element of the level Hecke algebra, weighted by its
coefficients on $G/K$. This is a linear function of the Hecke element and
can also be written as `translationSum` indexed by the product of the
support and $K/J$.

Assume that the index is nonzero in the coefficient field. For two Hecke
elements $a,b$, the sample of $ab$ at $g$ equals the composition of their
samples at $g$ provided $T$ is invariant under right multiplication by $J$
on the left translate by $g$ of the product of the two supports in $G$.

The proof uses the formula `heckeAct_apply` in `LevelHeckeAlgebra` to expand
$ab$ as a sum of translates of $b$. On each translate, the representative
of a product coset may differ from the product of the representatives by
an element of $K$. Left multiplication by that element permutes $K/J$,
and right invariance of $T$ removes the error in the choice of representative
in this permutation. Finally, $b$ is fixed by $K$, so each translating
element for $a$ can be multiplied on the right by any representative of
$K/J$. Averaging these equalities yields the stated composition formula.
