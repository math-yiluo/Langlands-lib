# Local cap maps on consecutive perverse columns

This calculation concerns the diagonal cap action in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.4.7 and Proposition 7.7.4.
Assume the comparisons of `ColumnPull`, in particular isomorphisms
$K_i[n-i]\simeq g^*(B_i[-i])$. Given a map $T:g^*A\to g^*A[-1]$,
`pullColumnEntry` is the morphism $K_i\to K_{i-1}$ obtained by inserting
the first shifted column, applying $T$, projecting to the next shifted
column and removing the equal shifts. Its definition uses neither a row
nor a point.

`pullColumnEntry_apply` evaluates this morphism in ordinary degree
$-j+n$. In total degree $i-j$ use `pullColumnIn_apply` to change base,
then apply $T$ and compare the projection in degree $i-j-1$ by
`pullColumnOut_apply`. Precomposing `capMatrixEntry_stalk` with the
inverse shift of the source identifies the composite in the claimed
ordinary degree.

`pullColumnEquiv` also allows a functor naturally isomorphic to ordinary
stalk evaluation. Naturality on `pullColumnEntry` gives the same formula
in these coordinates. For a derived action and a lifted class with the
specified stalk value, `HasColumnValues.of_pull` applies this calculation
to the local cap generator. Under the tensor compatibility and row
coordinate hypotheses, `HasColumnValues.of_local` then identifies the
entire diagonal block on each column. This argument assumes the local
lift and the comparison data.
