# Simultaneous compact cuts on a localized Levi

This construction treats the distinguished place in the products of
Arthur, *A stable trace formula III*, §3, pp. 39–41, (3.10)–(3.14).
A local test on a $K$-group is represented on a disjoint union of
components. We allow an orbital value to depend on several components.

`LeviComponentCuts` gives local spaces $H_i$, representatives $r_i$,
orbital evaluations $o_i$ indexed by $A_i$, compact subspaces $C_i$,
and `CompactOrbitalCut` for the image of the same central torus in each
component. `compactOrbitalCut_ac` gives one source of such a cut for
central almost compact functions in a height chart.
`CompactOrbitalCut.restrict` also allows restriction to any subspace
whose membership is preserved by shrinking the support.

For a family of finitely supported coefficients $d(q)$ on the disjoint
union of the $A_i$, `orbital` evaluates the sum
$$
  \sum_{(i,a)\in\operatorname{supp}d(q)} d(q)_{i,a}\,o_i(f_i)(a).
$$
The `representative` evaluates $r_i(f_i)$ on the component of its
argument. `onDomain` evaluates it at the distinguished coordinate of a
point of the central height domain.

To prove `heightDomainCut`, project the given compact set to this
coordinate. Each component has compact preimage under its closed
embedding. For a finite list of arguments $q$, take the union of the
supports of $d(q)$. Its preimage in each $A_i$ is finite. Apply the
component cuts to these sets and assemble their results. The resulting
function belongs to the product of the $C_i$, has no new nonzero
values, and preserves each requested orbital sum term by term. A central
translate projects to the translate by the corresponding local central
element, which gives agreement on the required translates.

`LeviComponentCuts.products` uses a linear identification at the
exceptional place with the product of the $H_i$, compatible with the
representatives and orbital sums above. The place is finite by the
hypothesis on `splittingCoordinates` in `LeviProductBounds`. Hence local
constancy and the central character law on each $C_i$ suffice for
`HeckeFactor` there. The construction takes `LeviProductBounds` and
ordinary `HeckeFactor` hypotheses at the other places as inputs. It
returns `HeightDomainProducts` for the Hecke space, with no further
compact replacement hypothesis on the global domain.
