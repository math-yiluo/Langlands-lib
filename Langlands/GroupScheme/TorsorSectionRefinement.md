# Restricting patches with sections

Let $G$ act on $Z$ over $S$. A `Patch.Refinement` is a commuting map
between the two spans of schemes over $S$. `Refinement.pullPairs` lifts
the functor `Refinement.pull` to the groupoids of patches with equivariant
maps to the restrictions of $Z$.

On each piece `restrictLeg` uses `QuotientObject.restrict`, so it includes
the comparison of the successively pulled back targets. Projecting to $Z$
reduces the matching equation on the new overlap to the old matching
equation by `pull_e_fst` and `square_fst`. Compatibility of the new
sections with morphisms follows from functoriality of the restriction
of quotient objects on each piece.

`restrictPairsIso` is the natural isomorphism from restriction of a global
pair followed by `pullPairs` to direct restriction to the new diagram.
The underlying patch morphism is `Refinement.restrictHom`. On each piece,
`restrictLeg_pullback` checks preservation of the section by projecting
to $Z$ and to the base of that piece. The naturality square follows from
the naturality square for patches of torsors by faithfulness of forgetting
sections. This comparison works for arbitrary maps of spans over a fixed
base and is independent of the gluing assertions.
