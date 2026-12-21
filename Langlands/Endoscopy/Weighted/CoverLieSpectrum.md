# Spectral comparison on the simply connected cover

`CoverDifferential.spectral_bound` is the spectral input for exponentiating
the projection of a topologically nilpotent tangent. Let $H$ be simply
connected and let $E$ be an algebraically closed ultrametric extension
field of characteristic zero. Suppose $p$ is a prime with norm less than
one in $E$ and $p>\dim\operatorname{Lie}(H)+1$. If all the eigenvalues of
the adjoint differential at $X$ have norm less than a given $R>0$, the same
holds in every algebraic matrix representation of $H$.

The proof first works over $E$. In `jordan_iff`, adding a commuting
nilpotent preserves the spectrum, since it preserves invertibility of each
scalar shift in both directions. The Lie Jordan decomposition is compatible
with every representation, so the spectrum of each differential can be
computed on the semisimple part of $X$. Place this part in a maximal torus,
which splits over $E$. The torus weight decomposition identifies each
eigenvalue with the differential of a character at the torus tangent.
Every root value occurs in the adjoint spectrum by applying the differential
to a nonzero root vector. Thus `torus_bound` applies to the additive map
from the character lattice to $E$ and proves `geometric_bound`.

For the ground field version extend the group, representation, adjoint
coordinates and vector to $E$. Simple connectedness and Lie dimension
survive this extension. Naturality identifies both tangent matrices with
those obtained by applying the field embedding entrywise. Compatibility of
characteristic polynomials with this operation finishes the proof.
