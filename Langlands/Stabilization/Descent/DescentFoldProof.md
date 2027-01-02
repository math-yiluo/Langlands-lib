# Scale ratios and even pairings under first return

`Langlands.Stabilization.Descent.descentFold` proves
[`DescentFoldStatement`](DescentFold.md). It takes a [realized row](DescentGeometry.md),
a [valid cycle](DescentCycles.md), the [first-return bounds](DescentReturn.md)
and a [simultaneous numbering](DescentNumbering.md) with $a>0$. It uses
`ReturnBounds.positive` and `ReturnBounds.rank` directly. Thus the rank
bound counts all $d$ copies of the component, even though the pairing
calculation uses just one copy.

## The multiple edge

Let $C(x,y)$ be the first root-to-coroot pairing in the given numbering,
with scales $b_x$. The second pairing is $C(y,x)$. The
[triple identity](NonstandardDiagramWeightsProof.md) `Bound.pairing` gives
$$
b_x C(x,y) = b_y C(y,x).
$$
In particular, $C$ is symmetric on each level since the scales are positive.
The lemma `multipleEdge` chooses a low vertex $x$ and a high vertex $y$
with $b_x=a$, $b_y=ra$ and $C(y,x)=-1$. The indices start at zero.

| First matrix | $x$ | $y$ | $r$ |
| --- | --- | --- | --- |
| $B_n$ | $n-2$ | $n-1$ | 2 |
| $C_n$ | $n-1$ | $n-2$ | 2 |
| $F_4$ | 1 | 2 | 2 |
| $G_2$ | 0 | 1 | 3 |

Choose copy zero using $d>0$. By `Copies.first`, its first pairings
agree with $C$. For a vertex $z$, let $t_z$ be the return length of its
lift in the selected factor, $s_z$ the scale of the partner of its
translated index, and $c$ the cycle period. By `Valid.scale`,
$$
b_z=c u_z,\qquad u_z=t_z s_z\in\mathbb N.
$$
Here $s_z=2$ for a `Short` partner and $1$ otherwise. The order $o$ of
the return on roots equals its order on the base, which is three for
triality and two otherwise. Since $t_z$ divides this prime, $t_z=1$ or
$t_z=o$. Cancelling $c>0$ gives $u_y=r u_x$ with $u_x>0$.

## Restrictions of the lifts

`Long` means the restriction to the fixed torus has a half among the
restricted roots. `Short` means it has a double. These properties pass
between the ambient first root and the chosen lift. Indeed the twist is
a permutation of a finite set, so every integer power equals a natural
power. Each step preserves the restriction by `twist_root` and
`resCh_twist`.

A long first root gives an even row by `left_pairing`, since its
restriction is twice a character. A short first root gives an even column
by the factor two in `left_sum`. Moreover, a long first root must have a
short partner. In fact `Geom.long_iff` and `S_of_long` give orbit pairing
sum two, whereas `Geom.short_iff` would give one. Thus the long root has
scale one. If it were its own partner, `left_iff` would force its dual
value to be $1$ and `right_iff` would force $-1$. This leaves only the
long-to-short case of `Matched`.

## Determining the levels

On $A_{2m}$ a lift of length one is long by `ReturnBounds.path`, so
$s_z=2$. A lift of length two gives $u_z=2$ or $4$ as well. The only
possibility for $u_y=r u_x$ is therefore $(u_x,u_y,r)=(2,4,2)$.

In every other host `ReturnBounds.ordinary` excludes short first roots.
The first root at $y$ cannot be long either, because $C(y,x)=-1$.
`Matched` then identifies it with its partner and $s_y=1$. Thus
$u_y=t_y$ is either one or $o$. The equation $u_y=r u_x$ forces $u_y=o$,
$r=o$ and $u_x=1$ by primality. This proves the equivalence of type
$G_2$ with triality. The lemma `ratio` also transfers the calculation
to every vertex of scale $q a$ for $q\in\mathbb N$, giving $u_z=q u_x$.

## Parity on the specified level

For two vertices of equal scale, a short partner at the column vertex
makes the entry even. Indeed `Matched` gives either a short first root
at that vertex, or a long one. The latter gives an even row and we use
symmetry. Thus `evenOrLength` leaves only the case where the column
vertex has $u_z=t_z$.

* On $A_{2m}$ the level $2a$ has $u_z=4$, impossible for a return length.
* On $D_m$ with involution, the same level has $u_z=2$. In the remaining
  case the pairing sum in `Valid.pairing` consists of the absolute entry
  and the entry with the returned coroot. Their sum is even by
  `ReturnBounds.fork`.
* On $A_{2m-1}$ both vertices of scale $a$ have $u_z=1$, hence return
  length one. The single term in the pairing sum is even by
  `ReturnBounds.fixed`.

The integral scale of the first lift multiplying each sum preserves
evenness. The exceptional and triality cases require no parity assertion.
