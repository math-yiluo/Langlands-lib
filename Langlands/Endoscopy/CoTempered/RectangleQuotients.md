# Cuspidal quotients for two transposed GL rectangles

Let $E$ be a $p$-adic field with its canonical topology. Let $a,n>0$ and let $\rho$
be a unitary supercuspidal class. Suppose the Tadić multisegments
$M=a(2,a)^\rho$ and $N=a(a,2)^\rho$ have Langlands heads $X$ and $Y$ on
$\mathrm{GL}_n(E)$. Thus the first label has two segments of length $a$, the
second $a$ segments of length two.

`RectangleQuotientsStatement` asks for a list $W$ of $2a$ cuspidal classes of
total rank $n$, with multiset equal to the cuspidal content of $M$. Opposite
positions have the form $\rho|\det|^s$ and $\rho|\det|^{-s}$ for real $s$.
Write $I(W)$ for the normalized induction of the chosen representatives in
list order. There must be ordered inductions $A,B$ of segment heads for
$M,N$, respectively, in the sense of `OrderedModel`, with

$$
  I(W)\twoheadrightarrow A,\qquad
  I(W^{\mathrm{rev}})\twoheadrightarrow B,\qquad
  I(W^{\mathrm{rev}})\twoheadrightarrow Y.
$$

Each arrow must span its space of intertwining maps (`SpanningQuotient`).
This condition concerns maps onto a specified representation. It makes no
assertion about Jordan–Hölder multiplicity in the inducing module.

## Origin

This is an internal ordinary GL comparison for the single block in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Proposition 4.5.1 and the proof of Proposition 4.5.2,
printed pp. 94–95 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The standard module of the block there is the product at twists $1/2,-1/2$.
The two labels arise by interchanging the two special linear factors as in
`MixedTadicLabels`. The three spanning conditions give a way to compare
operators via ordinary quotient maps. They are additional derived assertions
for this approach. The proof of Proposition 4.5.1 in the paper uses classical
groups under Hypothesis 4.4.2.

To see the choice of orders, write $j$ for the twist by $j-a/2$. Reading the
first rectangle in increasing order within each segment gives

$$
 W=(1,\ldots,a,\ 0,\ldots,a-1).
$$

In its reverse, moving $a$ to follow $a-1$, then $a-1$ to follow $a-2$,
and continuing gives $V=(a-1,a,\ a-2,a-1,\ldots,0,1)$. Every crossing is
between labels differing by at least two. This is the increasing order within
each segment of the second rectangle. Thus the expected quotient maps come
from the defining segment quotients and commutation of unlinked singletons.

For the spanning conditions, the relevant test for each ordered product
is the tensor of the reversed word in its upper Jacquet module, by
second adjointness and reversal of the Levi. For either word $W$ or $V$,
the reverse concatenates decreasing rows in order of increasing start.
It can occur in just one shuffle of those rows. Indeed the first entry of
each row is larger than every entry of the preceding rows, so the first
row must be read in full before the second can start, and so on.
An upper bound of one on the resulting Jacquet multiplicity for $B$ would
also pass to $Y$ by exactness. This module states the comparison without
proving it.
