# Lifting the socle of an exterior module

`Langlands.Algebra.exteriorSocle` proves
[`ExteriorSocleStatement`](ExteriorSocle.md). Let $A=\bigwedge_F V$ and write
$B_s$ for the ordered basis monomial indexed by $s\subseteq I$. The key is
that a basis of the top image $J=B_I M$ lifts under $B_I$ to a free
$A$-basis of $M$ whenever $J$ contains every vector killed by all nonempty
monomials. We use the given compatible $F$-action on $M$ throughout.

## Bounding the dimension of the module

Choose an $F$-linear projection $p\colon M\to J$ that restricts to the
identity on $J$. In `ExteriorSocle.dimension_bound` the map
$$
D\colon M\longrightarrow\prod_{s\subseteq I}J,\qquad
x\longmapsto (p(B_s x))_{s\subseteq I}
$$
is injective. Indeed, for $x\ne 0$, the empty monomial acts as the identity,
so there is a subset $s$ of greatest cardinality with $B_s x\ne 0$.
Multiplying on the left by a nonempty monomial either repeats a generator
or yields a longer monomial up to sign. In both cases the result on $x$ is
zero (`ExteriorSocle.detect`). Thus $B_s x$ lies in $J$ by hypothesis and
the $s$-coordinate of $D(x)$ is nonzero. Since the subsets of $I$ index a
basis of $A$, this gives
$$
\dim_F M\le (\dim_F A)(\dim_F J).
$$

## Lifting a basis

Let $r=\dim_F J$ and choose $y_1,\ldots,y_r$ in $M$ so that the $B_I y_i$
form an $F$-basis of $J$. Suppose $\sum_i c_i y_i=0$ with $c_i\in A$ and
at least one $c_i\ne 0$. Choose a shortest monomial $B_s$ occurring with
nonzero coefficient in any $c_i$. Write $d_i\in F$ for its coefficient in
$c_i$.

`ExteriorSocle.complement` gives a signed multiple $a$ of $B_{I\setminus s}$
such that $a c_i=d_i B_I$ for every $i$. Indeed, if a term $B_t$ of $c_i$
survives multiplication on the left by $B_{I\setminus s}$, then $t\subseteq s$.
By minimality $|t|\ge |s|$, so $t=s$. The inverse of the permutation sign
makes $a B_s=B_I$. Acting by $a$ on the relation now gives
$\sum_i d_i B_I y_i=0$, contradicting the fact that some $d_i\ne 0$.
This proves $A$-linear independence (`ExteriorSocle.independent`).

Consequently the $A$-linear map $A^r\to M$ sending $(c_i)$ to
$\sum_i c_i y_i$ is injective. After restriction of scalars its source has
$F$-dimension $r\dim_F A$, the upper bound just proved for $M$. Equality
follows, so the map is surjective and hence an $A$-linear isomorphism.
This also covers $J=0$, when the bound forces $M=0$, and $I=\varnothing$,
when $B_I=1$.

This algebraic criterion is motivated by the freeness problem in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.1,
pp. 122–123. Applying it to cohomology would require verifying the socle
hypothesis for the geometric action.
