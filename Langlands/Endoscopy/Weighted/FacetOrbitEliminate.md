# Elimination of positive root components

`Orbit.eliminate` is a triangular elimination argument for the adjoint
representation in chart coordinates. Let $X$ be a regular lift and let $S$
consist of positive-degree roots with every root outside $S$ of degree at most
every degree in $S$. Suppose the vector with coordinates $(X,z)$ is fixed over
the tame field and $z$ vanishes off $S$. The result is a group point fixed
over the same field which carries this vector to $(X,0)$.

For a root $a$ of least degree $j$ in $S$, `eliminate_one` uses the inverse
root point of `FacetOrbitRoot` with parameter $-z_a/X(\alpha_a)$. The parameter
is defined by regularity and belongs to the tame field by coordinate descent.
`root_fixed` gives fixedness of the group point. By `displacement`, acting on
$(X,0)$ adds exactly the root term with coefficient $-z_a$.
On the vector with coordinates $(0,z)$, `root_unipotent` and
`Chart.adjoint_sub_mem_above` put the change in degrees at least $j+1$.
Thus the toral coordinate stays equal to $X$, the $a$ coefficient vanishes,
and every other coefficient of degree at most $j$ stays unchanged.

Removing $a$ preserves the condition on the outside degrees and the support
bound. Naturality of the adjoint action preserves fixedness. Strong induction
on $S$ finishes by composing the resulting group points, with the identity
for the empty set. The set is an upper bound for the support, so new terms
of higher degree cause no problem.
