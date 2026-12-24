# Torus evaluation and the norm test

This module implements the point calculations for the auxiliary torus of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
Lemma 3.2.D. `eval_eq` identifies `WeilGm.cocharacterValue` in the splitting
invariant with `Rigid.cocharacterEval` by comparing their underlying maps
on affine points after base change.

A `Family` consists of equivariant cocharacters $y_x$ and units $b_x$ with
$y_{-x}=-y_x$ and $b_{-x}=b_x$. The evaluations $y_x(b_x)$ at opposite roots
are inverse points. Applying the sign-change product gives a locally constant
cocycle and its class `changeClass`. The class is functorial under maps of
tori carrying one family of cocharacters to the other. An equivariant
factorization $b_x=d_xd_{-x}$ makes the class trivial, by the coboundary
formula applied to $y_x(d_x)$.

Now identify the cocharacters of a torus $S$ with the signed lattice and
use the family of vectors $e_x$. In the tensor presentation of $S(K)$,
`coord` applies the integer linear form $f\mapsto f(x)$ to the cocharacter
factor. Thus the $x$-coordinate of $f(u)$ is $u^{f(x)}$. Induction from
pure tensors gives inversion at $-x$ and compatibility with Galois action.

For positive $x$ the $x$-coordinate of the change cocycle is $1$ if
$\sigma^{-1}x$ is positive and $b_x$ otherwise. If the cocycle is
$t/\sigma(t)$, the stabilizer of $x$ fixes $u=\operatorname{coord}_x(t)$.
An element $\tau$ carrying $x$ to $-x$ then gives $b_x=u\tau(u)$. This is
`IsRootNorm`. For a negative representative apply the same argument to
$-x$, which has the same stabilizer and the same scalar. The calculation
recovers the norm implication directly on the signed torus.
