# The Lie algebra discriminant on singular orbits

In J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de
Lie p-adiques*, J. reine angew. Math. 465 (1995), I.5, p. 45, the
discriminant at \(X=X_s+X_n\) is the determinant of \(\operatorname{ad} X\)
on \(\mathfrak g/\mathfrak g_{X_s}\). Its absolute value enters the
weighted orbital integral in III.1, p. 48, through a square root.

For a finite-dimensional Lie algebra \(L\) over a field \(F\), write
\(A=\operatorname{ad} X\) and \(W=\bigcup_{r\geq 0}\ker A^r\).
`orbitalDiscriminant F X` is the determinant induced by \(A\) on \(L/W\).
This description works without choosing Jordan components.

`OrbitalDiscriminantStatement` states the following facts.

* The determinant is nonzero. Scaling \(X\) by \(c\in F^\times\) scales
  the determinant by \(c^{\dim_F(L/W)}\).
* When `Weighted.lieDiscriminant F X` is nonzero, the two determinants
  agree. The latter uses the quotient by \(\ker A\), and its nonvanishing
  holds in particular in `LieKernel.Regular`.
* If \(\operatorname{ad} S\) is semisimple, \([X,S]=0\) and
  \(\operatorname{ad}(X-S)\) is nilpotent, then \(W=\ker(\operatorname{ad} S)\).
  This kernel is \(A\)-invariant and the quotient determinant is precisely
  the one above with \(X_s=S\).

The key linear algebra is that the commuting nilpotent summand accounts
for the action on the generalized zero eigenspace, while the quotient has
invertible action. The statement does not assert existence of Jordan
components in a given Lie algebra.
