# Excluding proper standard parabolics by rational eigenvalues

Let $G$ be connected reductive over a field $k$ of characteristic
zero. The tangent condition `HasEllipticSpectrum X` asks that
$\operatorname{ad} X$ be semisimple and that the adjoint action of
every rational tangent vector commuting with $X$ have no nonzero
eigenvalue in $k$.

`Langlands.Endoscopy.LieGlobal.ParabolicEigenvalueStatement` says that
such an $X$ lies outside the Lie algebra of every standard rational
parabolic defined by a proper subset of the simple relative roots.
Membership in the Lie algebra is tested by the underlying point over
the dual numbers. The maximal split torus and the generic cocharacter
defining the simple roots are arbitrary.

This is an internal sufficient condition for the parabolic exclusion
used in Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §10.8, p. 222. The statement does not identify the spectral
condition with regular ellipticity and does not require regularity.
