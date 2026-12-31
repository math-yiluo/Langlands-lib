# Comparing the mixed and diagonal signs

`mixedHeadMaps` proves [`MixedHeadMapsStatement`](MixedHeadMaps.md) assuming
[`MixedHeadPlacesStatement`](MixedHeadPlaces.md). This is the component
calculation for the signed correction in AGIKMS Lemma 7.6.1. We use the
[block conventions](MixedInduction.md) with $n=2x-1$. Write $X$ for the
base, $Y$ for its mixed extension and $Z$ for its diagonal extension.

## Placing the occurrences

The mixed addition is the single block $(\rho,n+1,2)$ indexed by `Unit`.
For the diagonal addition, `diagonalList` enumerates
`Option (PLift (0 < M.n))`. The index `none` gives $(\rho,n+2,1)$.
When $n>0$ there is a unique `some` index, giving $(\rho,n,1)$.
At $n=0$ there is no such index. Mapping the full block multisets through
$b$ therefore gives the two addition formulas required by
`MixedHeadPlacesStatement`. The good-type tests agree with the base test
in both applications since $Z$ has the same group as $Y$. This constructs
a pair of placements $P,Q$. The rest of the proof uses `Places.Laws` for
**any** such pair, so repeated labels need no canonical ordering.

## The shift and the correction

Every old good block belongs to the full multiset of $X$. Its presentation
as a block of `discrete M.base` gives Arthur length one by `baseArthur`.
The mixed block has Arthur length two, so `Places.Laws` identifies $s_Y$,
the Arthur element of $Y$, with the single new basis vector. Restriction
along $P$ preserves the old basis vectors and kills this one. Thus $s+s_Y$
and $s$ have the same restriction $v$ to $X$.

Let $a$ be the coordinate of $s+s_Y$ at the mixed occurrence. By definition,
`correct` puts $v$ on the old positions of $Q$ and $a$ on every new one.
In particular, at $s=0$ we have $v=0$ and $a=1$. The proof `zero` checks
these coordinates against `correctionElement` on the old positions, the
upper position and, when present, the lower position. The result is the sum
of the two new generators for $n>0$ and just the upper generator for $n=0$.

## Determinants and splits

`dimensions` computes the total dimension of each addition. The mixed
block has dimension $2d(n+1)$. The diagonal blocks contribute
$d(n+2)+dn=2d(n+1)$ for $n>0$, and the upper block alone contributes $2d$
for $n=0$. The diagonal coordinates agree, so their determinant contribution
is $a$ times the **total** dimension modulo two, even when the individual
dimensions are odd. Both additions therefore contribute zero. The
determinants of $s$ on $Y$ and of its correction on $Z$ both equal that
of $v$ on $X$.

Finally apply the two split formulas of `Places.Laws` to $s+s_Y$ on $Y$
and to `correct` applied to $s$ on $Z$. Both start from the same negative
and positive multisets of $v$. When $a=0$ each extension adds all its new
blocks to the positive part, leaving the negative part unchanged. When
$a\ne 0$ each adds them to the negative part, leaving the positive part
unchanged.
