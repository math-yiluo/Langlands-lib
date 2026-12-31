# Finite systems for eventual matching on lattice cosets

Consider additive topological groups $X,Y$ with compact open exhaustions.
For each comparison $j\in J$, each level $l\in\mathbb N$ and each row
$i\in I_j$, let $A_{jli},B_{jli}$ be complex-valued functions on the
respective Schwartz–Bruhat spaces. `EventuallyLinear` for comparison $j$
means that for any two tests and two complex coefficients the linearity
identity holds at all sufficiently large levels, simultaneously for all
$i$. The threshold may depend on the tests and coefficients. This allows
chart transport that agrees with linear operations once the supports
are small enough.

`TailCosets` is the following condition on finite systems. For each source
lattice coset indicator $x$, fix finitely many target lattice coset
indicators $y_1,\ldots,y_k$. For every finite $S\subseteq J$ there must
be a bound $N$ such that **every finite list** of equations
$$
 A_{jli}(x)=\sum_{m=1}^k c_m B_{jli}(y_m),
 \qquad j\in S,\quad l\ge N,\quad i\in I_j,
$$
has a solution with common coefficients on that list. The list can mix
levels. The coefficients may depend on the list, and the target cosets
are chosen before $S$ or $N$.

`TailCosetsStatement` says that under eventual linearity on both sides,
this condition is equivalent to the following matching property. For every
source test $x$ there is one target test $y$ such that for each $j$,
eventually in $l$, all rows satisfy $A_{jli}(x)=B_{jli}(y)$.

This is a variant of the finite span argument in
[CosetTransferStatement](../Tempered/CosetTransferStatement.md) for the
shifted comparisons in [PrincipalRayStatement](PrincipalRay.md). The
extra step uses finite dimension of the space of coefficients with one
additional homogenizing coordinate. The subspaces defined by eventual
agreement for each $j$ have the same intersection as some finite
subfamily. This permits separate thresholds for different comparisons.
