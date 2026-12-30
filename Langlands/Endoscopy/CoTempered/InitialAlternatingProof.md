# Why moving one constituent suffices

`initialAlternating` proves [the rank-one assertion](InitialAlternating.md).
Positive even multiplicity is at least two, so `InitialSupported.remove`
gives removal of a pair.

Write $[u]$ for the basis vector at a code $u$. Fix a discrete $t$ whose
parameter contains no block on the $b$ line, and suppose
$[j(\sigma)]\le I[j(t)]$. The coefficient at $j(\sigma)$ is positive, so
$I[j(t)]$ is nonzero. The [movement hypothesis](InitialMovement.md) supplies
a code in its support that $a$ moves.

`InitialSupported.isolated` gives both the splitting
$I[j(t)]=[j(x)]+[j(y)]$ and the exact derivative $F[j(\sigma)]=[j(t)]$.
Since $a$ fixes $j(t)$ and commutes with induction,

$$
[a(j(x))]+[a(j(y))]=[j(x)]+[j(y)].
$$

The moved code is one of $j(x),j(y)$. The equality of sums puts both
images in this same pair. Thus the moved code goes to the other code,
and injectivity of $a$ forces the return map, as shown in `two_swap`.
Since $j(\sigma)$ is also one of these codes, this gives
$[j(\sigma)]+[a(j(\sigma))]=I[j(t)]=IF[j(\sigma)]$.
The argument only uses splitting at a column with a specified member.
