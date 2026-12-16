# Rational determinants for a lattice stable under a quadratic generator

Let $L/\mathbb Q$ be quadratic. For $x\in L$ outside $\mathbb Q$ and an
$L$-basis $b$ of $V$, `CrystalPeriod.quadraticBasis` is the rational basis
with blocks $(b_i)$ and $(x b_i)$ in that order. It reindexes the tower
basis from $(x,1)$ and $b$.

`QuadraticLatticeOrderStatement` takes an isomorphism
$e:V\longrightarrow\mathbb Q\otimes_{\mathbb Z}\Lambda$ and an integral
basis $w$ of $\Lambda$ indexed by the same two blocks. Multiplication by $x$
through $e$ must preserve the image of $\Lambda$. Assume $x^2-tx+d=0$ with
$t,d\in\mathbb Z$ and that this polynomial has no root in $\mathbb F_p$,
equivalently that its reduction is irreducible. The matrix whose columns are
$e(b_i)$ and $e(x b_i)$ in the rational extension of $w$ has nonzero
determinant and its `rationalOrder p` is even. The vectors $e(b_i)$ may
have denominators, including factors of $p$.

This is a lattice calculation for the rational normalization of a period
frame. Its source is the determinant interpretation of index in
`Submodule.natAbs_det_basis_change` and the quadratic action on the quotient
after clearing denominators. A denominator contributes a power with exponent
$2\#I$, while a nonzero element of order $p$ and its image under $x$ span a
stable plane over $\mathbb F_p$.
