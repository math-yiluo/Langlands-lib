# Expanding a segment along its twist line

For an ordinary segment $\Delta$ of length $s$ and an integer $m>0$,
`Segment.expand` keeps its supercuspidal base and sets its length to $ms$.
Its degree is therefore $m$ times the original degree. This construction
models a string of $m$ consecutive blocks when one step along the string
shifts the ordinary base by $s$ twists.

## Identifying the block

`Segment.eq_of_head_equiv` recovers a segment from any head up to equivalence
after reindexing at a common degree. Indeed, the quotient map in the head
condition exhibits the representation as a subquotient of the increasing
induction of its supercuspidal members. Transport this subquotient along the
equivalence. The two multisets of members are now supercuspidal supports of
the same irreducible representation, hence equal by
`glSupercuspidalSupportUniqueness`. Equality of their underlying sets gives
equality of the segments by `eq_of_support_eq` and freeness of integral twists.

## Comparing the intervals

Suppose $\Gamma$ is $\Delta$ twisted by $ks$, for $k\in\mathbb Z$.
`Segment.isLinked_expand_of_offset` takes the intervals $[0,m)$ and
$[k,k+l)$ with $l>0$, assuming that they touch or overlap and neither
contains the other. The expanded segments have inclusive coordinates
$[0,ms-1]$ and $[ks,(k+l)s-1]$ on the same line. For $k>0$, multiplication by
$s>0$ preserves the strict order of the endpoints and the weak inequality
expressing contact. This gives precedence by the integral interval criterion.
Otherwise noncontainment forces $k<0$, giving the reverse precedence.
Either precedence gives linkage.
