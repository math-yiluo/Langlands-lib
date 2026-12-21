# Discreteness of the fixed central quotient

`EndoscopicDatum.discrete_centerQuotient` proves the topological fact used
in Kottwitz's elliptic comparison (1984, §7.3, p. 630). For an elliptic
`EndoscopicDatum` in a reductive matrix model with `HasFiniteAction`, the
space `D.CenterQuotient` is discrete. This argument allows a twist.

Write $G$ for the ambient dual group, $H$ for `D.dual`, $E$ for `D.group`
and $Z=Z(G)$. Let $C$ denote `D.centerFixed`, the subgroup of $Z(H)$ on
which every $x\in E$ acts by conjugation trivially modulo $Z$. Write
$x_1$ for the matrix coordinate of $x$. We show that $C\cap Z$ contains
a neighborhood of the identity in $C$. The conclusion follows because
$C\cap Z$ is then open in $C$ and the quotient topology on
$C/(C\cap Z)$ is discrete.

## Infinitesimal fixed points

Algebraicity makes $G$ closed in the analytic topology, since evaluation
of each defining polynomial is continuous. The centralizer in $G$ of the
distinguished matrix is closed and so is its identity component $H$.
Centralizers and the conditions $x_1 z x_1^{-1}z^{-1}\in Z$ are closed,
so $C$ is closed as well. By `exists_nhds_one_subset_expUnit_image` from
`Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus`, each
point of $C$ sufficiently near $1$ is $\exp X$ for a matrix $X$ such that
$\exp(tX)\in C$ for every real $t$.

For each $x\in E$, differentiating the commutator
$x_1\exp(tX)x_1^{-1}\exp(-tX)\in Z$ at zero shows that
$A_x=x_1 X x_1^{-1}-X$ commutes with every element of $G$.
Suppose $x_1$ acts on $G$ as conjugation by $g\in G$. Differentiating
this equality of actions along the same exponential gives
$A_x=gXg^{-1}-X$. Since $g^*\in G$, the adjoint $A_x^*$ commutes with $g$.
Consequently

$$
\operatorname{tr}(A_x^* A_x)
=\operatorname{tr}(g A_x^* X g^{-1})-\operatorname{tr}(A_x^* X)=0.
$$

The left side is the sum of the squared absolute values of the entries of
$A_x$, so $A_x=0$. This is where stability under conjugate transpose is used.

## A finite sum

Pull back the finite-index subgroup of $W$ given by `HasFiniteAction` to
$N\le E$. Every element of $N$ fixes $X$ by the preceding argument.
Choose representatives $r_q$ of the left cosets $q\in E/N$ and put

$$
Y=\sum_{q\in E/N} (r_q)_1 X (r_q)_1^{-1}.
$$

Conjugation by $x_1$ permutes the summands by $q\mapsto xq$, since
$r_{xq}^{-1}x r_q\in N$. This works without normality of $N$. Each
summand belongs to the real Lie algebra of $H$ because $E$ normalizes its
kernel over $W$. Thus $Y$ belongs to that Lie algebra and $\exp(tY)$
lies in $H$ and centralizes $E$. The resulting continuous curve passes
through $1$, so ellipticity puts all its values in $Z$. Differentiation
gives that $Y$ commutes with $G$.

Now $Y-\sum_q A_{r_q}=[E:N]X$ commutes with $G$. Dividing by the
positive index gives the same assertion for $X$. Hence $\exp X\in Z$,
as required. This local proof gives discreteness directly and makes no
claim about the cardinality of the quotient.
