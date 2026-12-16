# Hasse parameters for prescribed local differences of virtual polarizations

Fix a regular rational similitude $\gamma$ in the Harris division algebra,
signature charts, and a family $\beta$ of local differences. Given a single
change $b_0$ with `β.Localizes b₀`, `VirtualChange.hasseChange` gives a
family of changes indexed by the product of the rational similitude Hasse
kernel and the relative Hasse kernel of the inclusion of the centralizer
of $\gamma$. The family depends on choices of representatives.

* `hasseChange_localizes` verifies the prescribed conditions at all places.
* `hasseChange_equivalent_iff` detects equality of indices by rational
  `VirtualChange.Equivalent`.
* `exists_equivalent_hasseChange` proves that every solution is rationally
  equivalent to one of these changes.

The localization test `VirtualDifferences.localizes_iff_gramRelatedAt`
compares each solution with $b_0$ by the Gram relation over all completions.
It uses the same identifications of the real, $p$-adic and other finite
completions as `HarrisKottwitzVirtualLocalization`. Commutativity of the
regular centralizer ensures symmetry and transitivity there and allows
products and quotients of symmetric units. Cancelling $b_0$ converts the
prescribed conditions into local triviality.

Apply `harrisRegularFormHasseEquiv` in reverse to the first index and
choose a Gram lift of the second by `LocalGramLift.relative_surjective`.
`LocalGramLift.change` combines them into a locally trivial change which
is then multiplied by $b_0$. Rational equivalence is unchanged by common
left translation. The separation and coverage therefore follow from
`LocalGramLift.change_equivalent_iff` and `LocalGramLift.exists_change`.
This describes the fibre given a base solution. It does not imply that
arbitrary local data have a global solution.
