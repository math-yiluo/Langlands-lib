# Naturality on points after a finite extension

Let $k$ be an algebraic extension of a finite field $F$. Suppose $X$ and $Y$
are schemes over $F$, with $X$ quasi-compact and quasi-separated and $Y$
locally of finite presentation over $F$. Specify the base changes $X'$ and
$Y'$ to $k$ by pullback squares, with projections $\pi$ and $\rho$ to the
original schemes. Let $f:X'\to Y'$ be a morphism over $k$.

For an endomorphism $\sigma$ of $\operatorname{Spec} k$, `PointNaturality`
means that whenever sections $x,y$ of $X'$ have $\pi y=\pi x\sigma$, their
images satisfy $\rho f y=\rho f x\sigma$.
`exists_finiteField_pointNaturality` proves this for all $\sigma$ over a
single finite intermediate field, which may contain a prescribed finite
subset of $k$.

The proof uses the finite presentation descent theorem
`exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation`
on the canonical pullbacks. The resulting finitely generated subalgebra is a
finite field by algebraicity and finiteness of $F$. The projections of $y$
and $x\sigma$ to the source over that field agree by the two pullback
projections. Applying the descended morphism and projecting to $Y$ gives
the desired equality.

`exists_finiteField_pointNaturality_pair` gives a common field for two
composable morphisms with these hypotheses on each arrow. Apply the result
first to the initial arrow, then to the second with the entire first finite
field as the prescribed set. This allows one Frobenius power for both arrows
when studying the torus and quotient of a semiabelian variety.
