# The two refinements and Weyl elements for GL₄

`Langlands.Endoscopy.TwistedGL.example343` proves
[`Example343Statement`](Example343Statement.md). The diagram is in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, Example 3.4.3, pp. 77–78
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## Matching and the two orders

The two outer blocks each have one string, of length $d=3$ and $d=1$
respectively. Reversing the outer shape and then applying the outer block
swap restores $(3,1)$. For the weight comparison in `matching`, the two
reversals of the row index cancel. Within a row, the bijection
$k\mapsto d-1-k$ negates $d-1-2k$ and preserves the dimension contributed
by the position. Reindexing the filtered sum for `width` by this bijection
proves equality of the widths at $a$ and $-a$ for every integer $a$.

For a zero-based level $j$, `entry` gives $d-1-2j$. Lean checks membership
of every entry in its row's support by finite computation. Reading the
entries backwards gives a strictly increasing enumeration of the right
length. By `Finset.orderEmbOfFin_unique` it is the increasing enumeration
of the support. Reversing again proves `level`, which identifies the
actual decreasing enumeration with `entry`.

Every entry has width one by direct computation. Thus the first refinement
consists of four singletons, and permuting them gives the same shape for
the second refinement. The slot count reduces to four, so the common order
isomorphism in the statement is the identity on `Fin 4`.

`first_weights` evaluates `entry` on each flattened label. To identify the
second order, `sort_slots` applies `Tuple.eq_sort_iff` to the negative
weights. Swapping slots three and four puts these negatives in increasing
weak order and keeps the zero from the first row ahead of the zero from
the second. Internal reversal exchanges slots one and three. The twist
reverses the four entries and changes their signs. Substituting the two
slot permutations gives all five tuples of doubled exponents.

| Order | Doubled exponents |
| --- | --- |
| First | $(2,0,-2,0)$ |
| Second | $(2,0,0,-2)$ |
| Internal reversal of the first | $(-2,0,2,0)$ |
| Twist of the first | $(0,2,0,-2)$ |
| Twist after internal reversal | $(0,-2,0,2)$ |

## Coordinate permutations

`coordinates` uses the first shape equality to replace its block
permutation function by that of the singleton shape. This keeps track of
the dependence of its domain on the shape. On singletons the convention
of `blockPermutation` sends slot $e(i)$ to $i$. Both slot permutations
are involutions. In one-based notation the coordinate calculations give
$w_1=(13)$ and $w_2=(34)$. Conjugation by coordinate reversal gives
$\theta(w_1)=(24)$ and $\theta(w_2)=(12)$.

The outer permutation moves the initial singleton of $(1,3)$ past the
three coordinates of the other block, giving the image list $(4,1,2,3)$.
The formula $w'=w_2^{-1}w\theta(w_2)$ gives $(23)$. After these substitutions,
Lean checks the equality

$$
w\theta(w_1)\theta(w_2)=w_1w_2w'
$$

by kernel computation on the four coordinates. This is an equality of
permutations. The dotted arrow on p. 78 is singular, and the calculation
assigns it no operator value.
