# Specialization to a line through possible poles

`MainDiagram.MixedLineStatement` gives a sufficient analytic condition for
the restriction in Steps 1 and 2 of AGIKMS, Theorem 6.5.1, p. 115. The
condition on denominators is an extra hypothesis of this implication.
Identifying denominators of specific normalized operators requires
separate input.

Put $p(s)=(s+\beta,\ldots,s-\beta,e_1,\ldots,e_k)$, where
$2\beta+1=b$. Use the six inductions of `Rectangle` over the full space
of parameters $p=(\lambda,\mu)$. For each, `Frame` gives a linear chart
from its fiber at the origin, equivariant for a common open subgroup $K$.
The four intermediate spaces on the two paths are assumed admissible
at that origin, which may differ from $p(0)$.

## Denominators

`Cleared` for an arrow with denominator $d$ requires an entire numerator
for every scalar coefficient in these charts, using arbitrary algebraic
dual functionals on the output. The numerator must agree with $d$ times
the coefficient where $d$ is nonzero. Values on the zero set are free.

* The two reorderings, both long maps and the sorted operator have a
  common entire denominator $d$ with $d(p(0))\ne 0$.
* The dotted operator has denominator $d$ times a finite product of
  entire functions, each nonzero somewhere, in individual coordinates
  $\lambda_i$, $\lambda_i+\lambda_j$ (including $i=j$),
  $\lambda_i+\mu_j$ or $\lambda_i-\mu_j$.

These coordinates have slope $1$ or $2$ on $p(s)$. Thus even if a factor
vanishes at $p(0)$, the line cannot lie in its zero set. A factor in a
difference $\lambda_i-\lambda_j$ would have constant argument on the
line and is allowed in $d$ only when nonzero at $p(0)$.

## Two restrictions

The conclusion asserts meromorphicity of every dotted coefficient on
the whole $s$-plane. It also asserts that for all sufficiently small
nonzero $s$ the full denominator does not vanish at $p(s)$ and
`Rectangle.Continues` holds on
$$z\longmapsto i\operatorname{Im}p(s)+z\operatorname{Re}p(s).$$
Here both three-arrow paths have meromorphic coefficients in common
charts and are continuous coefficientwise at $z=1$. Admissibility is
used to pass from single arrows to paths by taking the invariants of an
open subgroup of $K$ fixing a given input. No regularity at $s=0$ on
the whole source of the dotted operator is asserted.
