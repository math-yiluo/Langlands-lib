# Separate character comparisons on the lift fibres

`KPSeparateCharacterComparisonStatement` is an internal sufficient condition
for `KPInvariantSpectralExpansionStatement`. The comparison on individual
fibres is stated here. This module proves the implication to the simultaneous
expansion.

## Finite character sums

Use the arithmetic and topological hypotheses of the invariant expansion,
with the cover and its faithful character packaged in `KPTraceCoverData`.
In rank $r+1$ with $r>0$, assume Mezo's first assumption. Fix the compatible
completion isomorphisms and the nonzero finite right invariant quotient
measure. Require a finite set $V_0$ such that for every finite $V$ containing
it, every compatible system of local split data and Haar measures at $V$,
and every orthogonal irreducible decomposition $B$ of the discrete part, the
following holds.

Fix a single member $i$ of the spherical metic cuspidal family and any
anti-genuine tests $f_v$ at $V$. Write $L_i$ for the genuine summands in $B$
which lift the given realization outside $V$, as in `TraceLift`. Require
complex weights $w$ summable on $L_i$ with two properties.

* At a summand in $L_i$, every choice of irreducible admissible covering
  components acting isotypically there gives $w(x)=\prod_v\Theta_{\pi_v}(f_v)$.
* For every choice of linear local components of $i$ and admissible covering
  character lifts $\tau'_v$ of them, the sum of $w$ over $L_i$ equals
  $\prod_v\Theta_{\tau'_v}(f_v)$.

Here the characters are distribution characters for the specified Haar
measures. The weights can depend on $i$ and on the tests. Both prescriptions
are conditional on the indicated representation data. The comparison makes
no assertion of existence of these local choices.

## Assembly

`KPTraceCoverData.countable_summands` uses second countability of the finite
central cover and its quotient, then of the corresponding $L^2$ space, as in
`KPTraceCentralLabels`. Balls of radii half the norms of chosen nonzero
vectors in distinct summands are pairwise disjoint by orthogonality.
Hence the family is countable. `realization_eq_of_parameters_eq` uses
`datum_eq_iff`, injectivity of singleton multisets and `kpLinearIndex_injective`
to identify the linear realizations of two equal systems of good parameters.

`kpInvariantSpectralExpansion_of_separateCharacterComparison` uses
`kpOutsideLiftFibre_compatible` and `CompatibleFibres.exists_labels` to fix
one label function before varying the tests. At every index take the trivial
unitary representation on the complex line. Its irreducibility follows from
simplicity of the submodule lattice and its integrated operators are given
by `integratedKernel`. These choices use the existential freedom in the
infinite-place data of the expansion.

Given the tests and a real label, apply `FibreLabels.assemble` to the separate
weights with the common integrated trace as scalar. This gives the convergent
expansions and support. For each $i$ it uses a representative with identical
parameters. The fibre at this representative equals $L_i$, so its pointwise
prescription gives the covering coefficients. Its underlying linear realization
also equals that of $i$, so the sum prescription applies to the very same
local character lifts and gives the asserted singleton coefficient.
