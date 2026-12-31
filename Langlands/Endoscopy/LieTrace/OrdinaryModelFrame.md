# Splitting at the bases of a full Levi family

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an
algebraic closure of $F$ and $\varphi:\Omega\simeq_F K$ an identification
of the separable closure with $K$. Use an ordinary context with the same
ambient group on both sides of the inner twist. Fix a `CoordinateModel`
with identity change of root datum for a pinned diagram on this ambient
group, a local Lie family on its full Levi and a `CoverAlignment` $L$ for
the simply connected cover and the cover pinning of the context.

`MatchesPairing L` asks that the index equivalence $e$ of the alignment
preserve all Cartan integers. For each ordered pair of cover indices $j,i$
this means

$$\langle\alpha_{e(j)},\alpha_{e(i)}^\vee\rangle_{\rm model}
=\langle\alpha_j,\alpha_i^\vee\rangle_{\rm cover}.$$

`exists_splitsOver` proves that, under this hypothesis, for every regular
toral point $X$ over $K$ giving the regular parameter $b$ after transport,
there is an `OrdinaryToralChart` at the family base for $b$ with splitting
projection `L.error`. In particular the projected function is independent
of $b$. The result assumes the alignment and the pairing condition.

The argument is derived from the chart and correction comparisons.

1. `OrdinaryToralChart.splitsOver` works over a separable closure that is
   algebraically closed. It takes an index map from the pinned cover to
   the ambient pinning. It assumes projected coroot identities for this
   map, equality of pairings and tangent values, the sign and twisted
   Galois laws and the corrected product identities with central projection.
   Transporting the ambient root datum proves membership in the chart's
   finite root set. `CorootImages` supplies the conjugating isomorphism and
   recognizes the roots by their pairings. The chart coordinates give the
   root differentials. These data form a `SplittingFrame`, whose splitting
   cocycle has the required projection.
2. For the full Levi, compose $e$ with the inverse index map of the model.
   The Levi coordinate identities transfer the pairing condition and
   identify the Cartan values of the correction with evaluations on $X$.
   The chart is chosen using the lifted diagonalizer. `cocharacters_eq`
   identifies the extension of each transported ambient coroot with the
   corresponding chart cocharacter. `projected` and `mapped_atUnit` then
   give the projected identities over $K$.
3. The alignment supplies the sign law, Weyl elements, Galois identities,
   products and centrality for this same lifted correction. Applying the
   chart criterion gives the stated splitting.
