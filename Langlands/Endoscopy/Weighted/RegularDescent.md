# Conditional reduction on strongly regular support

`Unramified.RegularDescentStatement` combines the alternatives of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.1,
p. 158, with the stable recursion and final comparison of §§6.4–5,
pp. 173–174. It is a statement for families of
[induced regular data](InducedRegular.md) over the characteristic-zero
local field of a `ModelField`. The residue field of the valuation
ring of the extension has prime characteristic \(p\).

For every regular generator one must supply one of the following.

1. `Excluded` gives support disjointness.
2. `Cancelled` gives cancellation under adjoint conjugation.
   Both vanishing arguments are proved in
   [RegularExclusion](RegularExclusion.md).
3. `CompactRegular` gives a [compact Lie diagram](CompactLieDescent.md)
   for the transfer and one for each node of the auxiliary stable
   recursion. `Descends` gives the [fibres](DescentRows.md) of the
   normalized transfer terms and of a finite central resolution at
   each node. The rows use the actual ordinary Lie families,
   characters, measures and Levi determinants of those diagrams.
   `expansions` sums them to give the ordinary Lie expressions.
   `standard` and `nonstandard` require the two regular Lie identities
   for the main diagram and every node. In particular the paired
   comparison uses the coefficient of §3.7 as corrected in the
   *Errata*, §1, p. 1.

The compatibility of the diagrams is specified before summing.
`InnerLink` identifies the Levis in two occurrences of the same
induced group, preserving the determinant and the relative index in
the stable descent coefficient. It compares the Lie subtraction
towers via their ordinary evaluations. `InnerLink.value_eq` transports
each stable value by `LieEvaluation.value_eq` and reindexes the sum.
A proper lift is linked to the base of the child diagram as required
by [stable lift descent](StableLiftDescent.md). Each original lift is
linked to the base at its root. The equivalence on original lifts
preserves the two indices in the outer coefficient. Given stable
descent at the nodes, `endoscopic_eq` reindexes the outer sum and
identifies it with \(J\).

The conclusion gives `RegularSupportIdentity` on the group sums,
comparison data for the whole family, `RegularData.OnRegular`, and
the individual evaluations of both forms on the regular generators.
The statement assumes the geometric alternatives and the indicated
Lie inputs. It does not construct them from an unramified group,
derive prime bounds for the induced diagrams, or extend equality
beyond regular support.
