# Isotypic finite components of discrete summands

`kpDiscreteFiniteComponent` proves `KPDiscreteFiniteComponentStatement`.
The proof adapts the commuting-action argument of
`FinitePlaceFactorOccurrenceProof` to the local central extension. The
admissibility and uniform dimension estimates come from
`CoverUniformAdmissibility`.

## Producing an occurrence

Restrict the unitary right action to the closed irreducible summand $X$.
At a finite place let $j$ be the inclusion of the twisted local group. The
coordinate equivalence is a homeomorphism by hypothesis, so continuity of
local inclusion and of the right action on each vector gives continuous
local orbits. The latter uses `continuous_kpL2RightAction_orbit` with the
projection formula for the rational lift and the finite invariant measure.

Every adelic element is $b j(z)$ with $b$ commuting with the entire image of
$j$, by `exists_eq_localCommutant_mul_localEmbedding` and the change of local
coordinates. The operators of all such $b$ form a family closed under adjoints,
since the action is unitary and their inverses also commute with the local
image. A closed subspace invariant under both this family and the local group
is therefore invariant under the adelic group. Thus on $X$ the two actions
are jointly irreducible.

Good lifted principal levels provide compact open subgroups in every identity
neighborhood. Together with the uniform bound and admissibility these facts
allow `UnitaryOccurrence.exists_admissible_occurrence` to produce an admissible
irreducible local representation and a nonzero intertwining linear map into
$X$. Compose the map with the inclusion into the ambient $L^2$ space.

## Density

Let $S$ be the sum of the ranges of all such local intertwining maps into $X$.
For any such map $T$ and a commuting element $b$, the composite $R(b)T$ with
right translation is again a local intertwiner into $X$. Hence translating
$T(v)$ by $b j(z)$ gives the vector $(R(b)T)(\pi(z)v)$ in $S$. Continuity
of each translation extends invariance to the closure of $S$. The closure
lies in $X$ because $X$ is closed, and is nonzero by the occurrence just
constructed. Irreducibility gives equality with $X$, as required by
`IsKPL2RightTranslationIsotypic`.
