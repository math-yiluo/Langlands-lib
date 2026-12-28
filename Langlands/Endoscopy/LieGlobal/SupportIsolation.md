# Simultaneous isolation in archimedean Cartan coordinates

`SupportIsolationStatement` is the arithmetic and topological part of the
argument in J.-L. Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §10.7, pp. 218–220, especially (3), (5) and (6) and the subsequent
choice of the neighborhoods at infinity.

For a number field $k$, choose a locally compact Hausdorff space $T_v$ at
each infinite place. A member $a$ of the finite indexing set specifies

* a matrix size $n_a$ and a compact set $C_a$ of matrices over the finite
  adeles, and
* at each infinite place, a continuous injective map $w_{a,v}$ from $T_v$
  to $k_v^{n_a}$.

`spectralSupport` consists of the tuples $z$ for which one polynomial over
$k$ gives both the characteristic polynomial of some matrix in $C_a$ via
`finiteScalar` and that of the diagonal matrix of $w_{a,v}(z_v)$ at each
infinite place. Using compact sets permits arbitrary compact bounds at the
exceptional finite places. In the split Cartan application the coordinates
are the weights of a faithful representation, with repetitions. One may
precompose them by the inverse Cartan identification and by Weyl actions to
test the other group in the same coordinates.

The union of the resulting sets meets each compact set in finitely many
points. Given any center $x$ and neighborhood of $x$ in the product, one
can choose a smaller product of compact neighborhoods whose intersection
with the union is contained in $\{x\}$. This allows the initial neighborhood
to impose regularity. No occurrence of $x$ is required. Relating conjugacy
to these characteristic polynomials, producing test functions and proving
nonvanishing are separate steps.
