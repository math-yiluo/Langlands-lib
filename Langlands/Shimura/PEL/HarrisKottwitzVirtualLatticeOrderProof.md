# Even order of the determinant on a quadratic lattice

`quadraticLatticeOrder` proves `QuadraticLatticeOrderStatement` for every
prime, including $2$.

First consider a finite abelian group $A$ with an endomorphism $F$ satisfying
$F^2-tF+d=0$. Suppose $p$ divides $|A|$. An element of order $p$ yields an
injection $i:\mathbb F_p\to A$. The additive map
\[
  (a,b)\longmapsto i(a)+F(i(b))
\]
is injective. Indeed, a kernel element with $b\ne 0$ would give
$F(i(b))=i(cb)$ for $c=-a/b$. Lifting $c$ to an integer shows that applying
$F$ once more gives $i(c^2b)$. The equation for $F$ would make $c$ a root
of the reduced quadratic. If $b=0$, injectivity of $i$ gives $a=0$.
The image is stable because $F$ acts there by $(a,b)\mapsto(-db,a+tb)$.
The induced endomorphism on the quotient satisfies the same equation.
Induction on $|A|$ therefore removes two factors of $p$ at a time, proving
that the exponent of $p$ in $|A|$ is even.

Now a rational root of the monic integral quadratic would be an integer by
integral closedness, giving a root modulo $p$. Thus $x$ is irrational and
`CrystalPeriod.quadraticBasis` gives a rational basis of $V$. Mapping through
$e$ gives a basis $B$ of the rationalization of $\Lambda$, so its coordinate
determinant $D$ in the extension of $w$ is nonzero. The lattice embeds in
$V$ using $e^{-1}$, and the stability assumption induces an endomorphism $F$
of $\Lambda$ satisfying the quadratic equation.

`IsLocalizedModule.exist_integer_multiples_of_finite` provides a single
nonzero integer $n$ clearing all the denominators of $B$. The resulting
integral family $v$ is independent by restriction of scalars. Its span is
stable since $F$ carries the first block to the second and satisfies the
quadratic equation. Extending the integral coordinate matrix to the rationals
gives $n$ times the matrix of $B$, hence its determinant is
$z=n^{2\#I}D\ne 0$. By `Submodule.natAbs_det_basis_change`, $|z|$ is the
cardinality of the quotient of $\Lambda$ by the span of $v$. This quotient
is finite and the preceding argument applies to it.

Finally, factoring $|z|$ as a power of $p$ times an integer prime to $p$
identifies the exponent with the additive order in the rational completion.
The calculation uses `rationalPrimePlace_valuation_prime` and `val_unit_nat`
from `HarrisKottwitzVirtualWittValuation`. Subtracting $2\#I$ times the order
of $n$ preserves parity and gives `rationalOrder p` of the unit defined by $D$.
