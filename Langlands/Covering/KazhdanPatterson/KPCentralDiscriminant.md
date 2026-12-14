# The adjoint discriminant under central multiplication

Let $A$ be a finite-dimensional algebra over an infinite field $F$, and write
$\eta(x)$ for the coefficient of degree $\ell$ in the characteristic polynomial
of $\operatorname{ad}x$, where $\ell$ is the Lie algebra rank. For a central unit
$s$ whose left multiplication is semisimple, `kpCentralDiscriminant` proves
that some $c\in F^\times$ satisfies

$$\eta(s(1+x))=c\,\eta(x)\qquad(x\in A).$$

The proof uses `kpAdjointSubstitution_factor`. Let $D$ be an injective
semisimple linear endomorphism such that $\operatorname{ad}(Dx)$ equals
$D\operatorname{ad}x$ and the two factors commute for all $x$.
`kpFittingDiscriminant` gives equality of the orders at zero, hence agreement
of regularity. At regular $x$ it also gives
$\eta(Dx)=\det(D|_Q)\eta(x)$ for a $D$-invariant space $Q$ of dimension
$\dim_F A-\ell$. Semisimplicity gives a $D$-invariant complement, so the
characteristic polynomial on $Q$ is a monic divisor of the characteristic
polynomial of $D$. There are finitely many such divisors. Their constant
terms, multiplied by $(-1)^{\dim_F A-\ell}$, give a finite list of possible
factors. At singular $x$ both sides vanish.

`kpAdjointSubstitution` represents $x\mapsto\eta(Dx)$ by a multivariate
polynomial in the coordinates of a fixed basis, using `LinearMap.polyCharpoly`.
The product of the differences $\eta(Dx)-c\eta(x)$ over the finite list
vanishes everywhere. `MvPolynomial.funext` over the infinite field makes this
a polynomial identity. Since the polynomial ring is a domain, one factor
vanishes identically. Evaluating at a regular point proves that its scalar is
nonzero. Finally, left multiplication by $s$ satisfies both identities for
$D$ by centrality, and adding $1$ leaves the adjoint endomorphism unchanged.
