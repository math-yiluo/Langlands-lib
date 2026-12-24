# Visibility in the filtration by outside fixed vectors

For the canonical right action on automorphic $L^2$, `HeckeDiscrete.outsideFixed W S`
consists of vectors of $W$ fixed by the outside subgroup for $S$. Its elements are
fixed under the prescribed level away from $S$. The subgroup has trivial components
at infinity and at the places of $S$. As $S$ grows the subgroup decreases and
`outsideFixed` increases. This filtration comes from keeping the full fixed
subspace in the definition of `HeckeDiscrete.Visible`.

## Density and visibility

For every closed invariant subspace $W$ and every initial finite set $V$,
`closure_iUnion_outsideFixed` proves

$$
\overline{\bigcup_{S\supseteq V} W^{K^S}}=W.
$$

Here $K^S$ is `CanonicalSelectedTrace.outside` for the specified local levels.
The result allows the vector and its open stabilizer to vary with the approximation.

* The image of the compact level at the initial stage is compact. The lemma
  `Ordinary.Spectral.eventually_away_mem` applies to this compact set and an open
  neighborhood of the identity. Discarding the archimedean places from the resulting
  finite set is valid since the outside subgroup already has trivial archimedean
  component. Thus `eventually_outside_subset` gives inclusion in the neighborhood
  at every sufficiently large level.
* Apply this inclusion to the preimage of any open subgroup of the finite adelic
  group. Every vector fixed under that subgroup is then fixed by all sufficiently
  small outside subgroups. The density assertion follows from
  `Langlands.Global.mem_closure_finiteLevel` and closedness of $W$.
* Each isotypic part is closed by construction, invariant by
  `SelectedTrace.invariant_part`, and nonzero because it contains the original
  irreducible subrepresentation by `le_isotypicPart`. Density gives a nonzero
  fixed subspace for some $S$. Monotonicity gives `eventually_visible` for all
  larger finite sets. The threshold can depend on the isotypic part.

These arguments establish visibility independently of the existence, uniqueness,
or restriction of the spectral labels.
