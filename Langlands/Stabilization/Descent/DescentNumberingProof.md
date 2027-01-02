# Simultaneous Cartan numbering from the scales

`Langlands.Stabilization.Descent.descentNumbering` proves
[`DescentNumberingStatement`](DescentNumbering.md) for a nonstandard triple
and a given positive-cost [profile](NonstandardBound.md). It constructs one
numbering of the specified component of the second simple system. Applying
$\tau$ to this list gives the first roots in the required order. The proof
uses the scale pattern in the profile and preserves its positive common
factor $a$. It does not require a classification of triples.

## Classifying the transpose

Write $C_G(x,y)$ for the pairing of the first root $\tau x$ with the first
coroot indexed by $\tau y$, and $C_B(x,y)$ for the corresponding pairing
on the second side. We classify $C_B^t$ on the component of $i$.

As in the [Gram matrix calculation for a based root datum](DescentShapeProof.md),
let $d_y$ be the squared length of the simple root at $y$ for the canonical
positive form on the integral root span. The matrix $C_B\operatorname{diag}(d)$
is twice the Gram matrix of the simple roots. Transposition therefore gives
the positive definite left scaling required for $C_B^t$ in `finiteTranspose`.
This finite Cartan property passes to the principal submatrix on the component.

The component contains $i$. A function constant along nonzero pairings is
constant on the component by induction on the generated equivalence relation
(`componentConst`). In particular, a block triangular decomposition has
constant block index, since opposite entries vanish together. This proves
indecomposability. The [finite Cartan classification](../../LinearAlgebra/FiniteCartanClassification.md)
now gives a bijection $e$ from the component to the indices of a standard
matrix $M$ with $M_{e(x),e(y)}=C_B(y,x)$.

## Locating the larger scale

Positive cost rules out the identity profile. In each remaining case the
scales are $a$ and $ra$ with $r\in\{2,3\}$. Both occur, since the profile
gives a minimum and a positive count of the larger value. Connectivity
then gives adjacent $u,v$ with $b_u=a$ and $b_v=ra$.

The [pairing identity](NonstandardDiagramWeightsProof.md) `Bound.pairing`
is $b_x C_G(x,y)=b_y C_B(x,y)$. Applying it at $(v,u)$ and cancelling $a$
gives the integral equality
$$
M_{e(u),e(v)} = C_B(v,u) = r C_G(v,u).
$$
Thus this nonzero entry cannot equal $-1$ (`ratio_dvd`). This excludes
$A,D,E$. For each of the four remaining matrices there is just one ordered
off-diagonal entry $M_{p,q}=-s$ with $s>1$. The crossing must be $(p,q)$,
and $r\mid s$ forces $r=s$ since both numbers are two or three.

The proof checks the following indices starting at zero. The set $P$
contains $q$, excludes $p$, and has constant membership across every
simple edge.

| $M$ | $(p,q)$ | $s$ | $P$ | $\#P$ |
| --- | --- | --- | --- | --- |
| $B_n$ | $(n-2,n-1)$ | 2 | $\{n-1\}$ | 1 |
| $C_n$ | $(n-1,n-2)$ | 2 | $\{0,\ldots,n-2\}$ | $n-1$ |
| $F_4$ | $(1,2)$ | 2 | $\{2,3\}$ | 2 |
| $G_2$ | $(0,1)$ | 3 | $\{1\}$ | 1 |

On simple edges the divisibility argument in both directions forces equal
scales. Hence the equivalence $b_x=ra\iff e(x)\in P$ holds at the two ends
of the multiple edge and propagates to the entire component. The same edge
calculation gives
$$
b_x M_{e(x),e(y)} = b_y M_{e(y),e(x)}.
$$
For a zero entry both sides vanish. Comparing with `Bound.pairing` and
cancelling $b_x>0$ yields $C_G(x,y)=M_{e(x),e(y)}$. Thus `recognize`
uses $e^{-1}$ for the required numbering and counts the larger values by
restricting $e$ to their indices.

The rank, ratio and count select the row of the supplied profile, with
one ambiguity when $n=2$ and $r=2$. In this case `rankTwo` reverses the
two indices simultaneously in the rows, columns and scale list. It changes
$B_2$ with scales $(a,2a)$ into $C_2$ with scales $(2a,a)$ and conversely.
