# Cup products and freeness over an exterior algebra

Let $b$ be a basis of an $F$-vector space $V$ indexed by a finite linearly
ordered set $I$. Write $B_s$ for the exterior basis monomial indexed by a
subset $s$ of $I$. Let $R$ be a finite-dimensional $F$-algebra with a left
$\bigwedge_F V$-module structure inducing its $F$-module structure. The
rings $R$ and $S$ need not be commutative.

`Langlands.Algebra.ExteriorCupFreenessStatement` takes two unital ring maps
$\alpha,p:R\to S$ and classes $c_s\in S$ with $c_\varnothing=1$. Suppose
that $f\mapsto\sum_s c_s p(f(s))$ is injective on families in $R$ and
$$
\alpha(x)=\sum_s c_s p(B_s\cdot x) \qquad (x\in R).
$$
If $B_I\cdot y$ is a unit of $R$ for some $y\in R$, then $R$ is free as a
left module over $\bigwedge_F V$.

This is an algebraic criterion motivated by Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 7.5.1, pp. 122–123. In the intended
application the two maps are pullbacks by the action and the second
projection, and the $c_s$ come from the first factor in a Künneth
expansion. Keeping $p(f(s))$ on the right avoids interchanging cup factors.
The criterion concerns the underlying module. It neither supplies the
geometric hypotheses nor asserts the existence of a homogeneous basis.
