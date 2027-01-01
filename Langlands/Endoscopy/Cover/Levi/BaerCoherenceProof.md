# Coherence of the disjoint union comparison

`Langlands.Endoscopy.Cover.baerCoherence` proves
[`BaerCoherenceStatement`](BaerCoherence.md) for the given double covers and
comparison maps. The laws follow from the signed tuple description of the
quotient in T. Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. 148 (2026), Definition 3.1.1 and Remark 3.1.3,
pp. 1237–1238, and the disjoint union in Remark 6.4.6, p. 1285.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

## Representatives and symmetry

By [`baerCoordinates`](BaerCoordinatesProof.md), `present` is an open
quotient map. Thus we can choose a `FullTuple` for each cover point. For a
pair with the same projection, `merge_present` applies `BaerComparison.join`
to these representatives. The result has the common base point, the product
of the signs and the two coordinate families at their respective inclusions.
Surjectivity of the index equivalence means these data determine the entire
output tuple (`join_unique`).

Swapping the actions, negations and label equations in pairs gives the
partition for the reversed order. Commutativity of sign multiplication makes
the original joined tuple a join in that order as well (`swap_join`).
Uniqueness therefore gives equal images for any two such comparisons.

## The empty summand

Suppose the first index set is empty. In `empty_equiv`, adjoining the unique
empty family identifies $\mu_2(\mathbb C)\times T(F)$ homeomorphically and
multiplicatively with the full tuples. Composing with `present` gives a
continuous open surjection $w$. If $w(z,t)=1$, projection gives $t=1$.
Then $w(z,1)=i_A(z)$, so injectivity of the kernel inclusion gives $z=1$.
This proves that $w$ is a multiplicative homeomorphism.

Write $m$ for the merge map, continuous as the quotient map followed by the
comparison homeomorphism. In `empty_first` the reindexing is
$$
L(y)=(w(1,p_B(y)),y),\qquad g(y)=m(L(y)).
$$
Joining tuples with all coordinates equal to one shows that
$m(i_A(a),i_B(b))=i_D(ab)$. Hence $g$ fixes the central signs. It is a
continuous homomorphism over the identity on $T(F)$, so
[`coverMap_bijective`](../CompactPushoutProof.md) gives bijectivity.
Both $p_D$ and $p_D\circ g=p_B$ are covering maps. Applying
`IsLocalHomeomorph.of_comp` shows that $g$ is locally a homeomorphism,
hence open, giving continuity of its inverse.

Joining the empty tuple of sign one to any representative of $y$ preserves
its sign and carries each coordinate to the second inclusion. This gives
`IsTupleReindex`. Factoring the pair with arbitrary sign as
$(i_A(z),1)L(y)$ now gives
$$m(w(z,p_B(y)),y)=i_D(z)g(y).$$
For an empty second set, `empty_first` applies to the composite of the swap
on pairs with $m$, using `swap_join`. This gives the reindexing along the
first inclusion and the formula $m(x,w(z,p_A(x)))=i_D(z)g(x)$.
Neither construction requires the other set to be inhabited.

## Reassociation

On a triple over one point, first join the representatives for $A,B$ and
for $B,C$. The identities `merge_snd` and `merge_fst` ensure that each
intermediate class still projects to the point of the remaining factor.
Join once more on each side. Both final tuples have the original base point,
and their signs agree by associativity. Every final index comes from one
of the three summands by surjectivity of the outer and inner equivalences
on the left. In each case the corresponding equality of composite
inclusions identifies the right coordinate with the same original one.
Thus the two final tuples are equal. Applying `present` gives equality of
the iterated merges in the final cover, even for different intermediate
index sets.
