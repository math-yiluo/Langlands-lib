# A test on the original compact directions for singular reflections

Let $F$ be a full coroot family and let $S$ be another real reductive
group represented in the same algebra. `F.IsSingleFlip S i g` requires
$\operatorname{Ad}(g)$ to fix the common kernel of the original roots
on the original Cartan, to negate the compact direction $L_i$ of the
$i$-th triple and to fix every other $L_j$.

`IsTransformedCartan.realized_iff_singleFlip` identifies existence of such
an element with realization of the reflection in the $i$-th transformed
root. The calculation uses `CayleyTransformedCartan`. Its reflection
formula on the compact Cartan subtracts $2r_iL_i$ from an element
$Z+\sum_j r_jL_j$. Evaluating on the common kernel and each $L_j$ gives
the required action. Conversely, summing the actions recovers the
reflection on the entire Cartan.

For a family in the identity component of $G$,
`noRealizedSingularReflection_iff` tests `HasNoRealizedSingularReflection`
at the family vector by excluding these individual changes of sign in
$G$. Indeed, the compact centralizer of the vector in the Lie algebra is
abelian by `CayleyCompactCentralizer`, so `HasAbelianCompactCentralizer.cartan_eq`
identifies every compact Cartan through the vector with the transformed
Cartan. The vanishing roots are the transformed roots and their negatives
by `IsTransformedCartan.cover`. Negating a root negates its trace-dual
vector and leaves its reflection unchanged. The test concerns single
changes of sign and permits products involving several directions.
