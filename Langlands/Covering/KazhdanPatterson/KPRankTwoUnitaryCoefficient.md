# The unitary coefficient at a rank-two diagonal power

For an invariant positive form $b$ and nonzero vector $x$, `kpUnitaryCoefficient` is
\[
  A(g)=b(x,\rho(g)x)/b(x,x).
\]
Cauchy–Schwarz and invariance give $|A(g)|\leq 1$. If $\rho(z)x=d x$, invariance gives $|d|=1$. If $w$ fixes $x$ and $w^{-1}g w=g^{-1}z$, then
\[
  b(x,\rho(g)x)= b(x,\rho(g^{-1}z)x)=d\,b(\rho(g)x,x),
\]
so $A(g)=d\overline{A(g)}$.

`KPPrincipalSeriesCharacter.rankTwoSphericalPair_scalar` identifies $d$ on every subrepresentation of the principal series. Take $z$ to be the scalar power lift of the uniformizer. The ambient central character action and its power formula in `KPRankTwoPrincipalCentre` give the product of the two uniformizer parameters. An injective intertwiner transfers the scalar action.

`KPPrincipalSeriesCharacter.rankTwoSphericalPair_coefficient` applies these facts to a nonzero vector fixed by the normalized integral lift. Take $g$ to be the lift `kpSphericalTorus` at $(1,0)$. The integral coordinate swap conjugates it to the lift at $(0,1)$ by `kpSphericalTorus_perm`. Multiplicativity and `kpSphericalTorus_constant` identify the latter lift with $g^{-1}z$. This gives the determinant norm, the coefficient bound and its conjugation identity without needing a formula for the spherical function in terms of the parameter sum.
