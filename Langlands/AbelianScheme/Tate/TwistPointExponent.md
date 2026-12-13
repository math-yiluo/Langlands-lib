# Inverse point loops on roots of unity

`HasRootPowerAction p φ q` says that a field endomorphism $\varphi$ sends
$x$ to $x^q$ whenever $x^{p^n}=1$ for some natural number $n$.

If an automorphism of the test spectrum fixes the point and its inverse
is induced by $\varphi$, this power action implies `HasTwistExponent` for
the inverse point loop. Indeed, the loop acts by precomposition on kernel
points. Naturality of the affine identification with roots of unity makes
that precomposition the field action. Taking the $q$-th power becomes
multiplication by $q$ in the additive notation of the Tate twist.

`pow_of_residueHom` obtains the field power action from a residue power
in an algebraic extension of a complete nontrivially normed ultrametric
field. Here $p$ is prime and a unit in the spectral integers. A root of
unity is integral since a positive power equals one. Its Galois translate
and its $q$-th power have the same residue and both solve $X^{p^n}=1$.
They agree by uniqueness of a root in a residue class for this unit
exponent. `hasTwistExponent_of_inv_residueHom` combines the two steps.
