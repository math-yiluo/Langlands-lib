# Restricting to the decomposition group

Halleck-Dubé, Definition 16.9 and Remark 16.10 (p. 153), compare the
weight at a place with the weight in global directions. In one real
cocharacter frame $e$, let $\sigma$ be the action of $\Gamma$ on the
root datum and let $f\colon\Delta\to\Gamma$ describe the local action.
An invariant cut $M$ for $\Gamma$ remains an invariant cut for $\Delta$.
The same restriction works for the two cocharacters of `LeviDirections`
and the norm invariances of `InvariantFrame`.

`InvariantCut.decompositionRestriction` is a `ChamberRestriction` for
the two relative root arrangements. The map on directions is the inclusion
of fixed Levi spaces. Its adjoint is the orthogonal projection in the
common frame. `localChamber` takes all absolute root indices whose global
relative roots belong to the given chamber and forms the set of their local
relative roots. By `inner_relativeRoot`, their evaluations on any global
direction agree before and after inclusion. Thus the map carries positive
sets to positive sets and respects containment.

To check regularity, suppose a relative root vanishes at a globally regular
Levi direction. Then its restriction to the global Levi flat is zero.
Evaluating at the vector cutting out $M$ shows that the absolute index
lies in $M$. That root vanishes on the entire local Levi flat, so this
vanishing is compatible with local regularity as well.

`corootHeight` puts the projected coroot in the fixed Levi subspace.
`project_corootHeight` uses the nested orthogonal projections to show
that the local coroot height projects to its global counterpart. This
step does not assume equality of the dimensions or lengths.
