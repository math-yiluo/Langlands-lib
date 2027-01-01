# Relative reduced norms and geometric comparison

Let $E/k$ be finite separable, $A$ and $B$ central simple over $E$ of equal
reduced degree, and $\Omega$ an algebraically closed extension of $k$. The
$k$-structures of the algebras factor through $E$.
`RelativeNormComparisonStatement` asserts that there exists an $\Omega$-algebra
isomorphism $e$ between $\Omega\otimes_k A$ and $\Omega\otimes_k B$ which fixes
the indicated copy of $E$. For every such $e$ it asserts two properties.

* Each other such isomorphism equals $e$ precomposed with conjugation by a
  unit of $\Omega\otimes_k A$ of relative reduced norm one.
* For a commutative $k$-algebra $R$ with a $k$-algebra map $f$ from $\Omega$,
  any $R$-algebra map $c$ between the two scalar extensions agreeing with $e$
  on $1\otimes A$ via $f$ preserves `UnitaryPoints.relativeNorm` on units.
  The values lie in the units of $E\otimes_k R$.

This is the algebraic comparison needed to pass from division algebras to
split algebras in Weil restrictions of norm-one groups. It combines the
embedding decomposition of a finite separable extension with matrix splitting
of central simple algebras. The first property comes from innerness of matrix
automorphisms and extraction of scalar roots in $\Omega$. The second comes
from the determinant description of reduced norm in each embedding component.
