# What the local meticity witness detects

Fix a cuspidal realization `S`, a finite place `v` and the field isomorphism `ev`
used in [`KPGlobalLiftStatement`](KPGlobalLiftStatement.md). Suppose `π` is an
irreducible representation over the adic absolute value completion and its pullback
along the entrywise map induced by `ev` satisfies `IsCuspidalRealizationLocalComponent`.
Under these assumptions `IsCuspidalRealizationLocalComponent.metic_iff_quotient_presentation`
proves

\[
  \texttt{IsKPMeticLocalComponent}\ n\ S\ v\ ev
  \quad\Longleftrightarrow\quad
  \texttt{HasKPMeticQuotientPresentation}\ n\ \pi .
\]

The predicate on the right means there is a representation `ρ` satisfying
`IsKPMeticRepresentation n ρ` and a surjective intertwiner from `ρ` to `π`.
Thus `ρ` is equivalent to a normalized induction whose essentially square-integrable
blocks pass the scalar character test on the roots of unity. This is a derived
criterion for the Library predicates. It makes no claim that the quotient satisfies
that same test or that an arithmetic example distinguishes the two conditions.

## Proof

The definition of a component uses the sum of the images of all intertwiners
from the source to the local restriction of `S`, together with a nonvanishing
condition. `componentWitness_of_surjection` precomposes each intertwiner with a
surjection. Its image stays the same, so the resulting family still spans and
contains a nonzero map.

Conversely suppose the restriction `σ` is spanned by images of the irreducible
`π`, one of which is nonzero. `exists_surjection_of_componentWitness` uses
`CompactSplitting.mem_isotypicPart_iff_modulePart` to identify the group algebra
module of `σ` with its whole `π`-isotypic component. It follows that this module
is semisimple. A nonzero intertwiner from `π` is injective, so the identity on
`π` extends along it to a retraction of `σ`. If another source `ρ` has images
spanning `σ`, some composite from `ρ` to `π` through this retraction is nonzero.
Irreducibility of `π` makes the composite surjective.

In the namespace `IsCuspidalRealizationLocalComponent`, `of_surjection` and
`iff_surjection` apply these arguments after the change of completion. The
entrywise homomorphism on general linear groups is surjective by applying the
inverse field map to the entries. Thus irreducibility survives pullback and the
intertwiner for the pullbacks already intertwines the original actions.
`nonempty_equiv` uses injectivity for a nonzero map from an irreducible source.
Finally `metic_of_surjection` takes `ρ` as witness and
`metic_iff_quotient_presentation` packages both directions. The isomorphism
argument requires irreducibility of both representations at the same place.
