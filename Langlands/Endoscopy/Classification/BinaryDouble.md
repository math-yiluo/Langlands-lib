# The two extensions of an invariant binary character

Let $U$ be the designated open identity subgroup of a `LocalGroup` $H$.
An `IndexTwo` datum chooses an involution $\epsilon$ outside $U$ with
$H=U\sqcup U\epsilon$. Suppose $\chi:U\to\mathbf C^\times$ has open
kernel and is invariant under conjugation by $\epsilon$.

`BinaryDoubleStatement` asserts the existence of two distinct admissible
irreducible classes of $H$ on complex lines, restricting to $\chi$ on $U$.
On these lines $\epsilon$ acts respectively by $1$ and $-1$, indexed by
`false` and `true` via `LocalGroup.reflectionSign`. These properties of a
class and a scalar are recorded in `LocalGroup.BinaryExtension`.

For **any** finite occurrence set in bijection with these two indices,
given classes and signs satisfying these conditions in the indicated order,
`LocalGroup.BinaryDecomposition` realizes the corresponding models as
`Summands` of the smooth induction of $\chi$. This includes inclusions,
projections and the identity resolution. On the inclusion with sign $s$,
left translation acts by $f(\epsilon x)=s f(x)$. The group action in the
induction is by right translation.

This is an elementary index-two calculation motivated by the full binary
orthogonal group in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Example 4.4.1, p. 89. In the split case
inversion fixes a self-dual torus character. The calculation isolates the
representation theory of this case and leaves the parametrization of
packet occurrences and the identification of any normalized operator separate.
