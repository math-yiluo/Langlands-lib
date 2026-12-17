# The coefficient field in the cup ring

Fix a prime $\ell$ and a field $K$ of positive characteristic different
from $\ell$. Let $X$ be separated and of finite type over $K$. In the ring
`cupRing ℓ X` of shifted endomorphisms of the unit, define

$$
\sigma_X:\overline{\mathbf Q}_\ell \longrightarrow \operatorname{cupRing}(X)
$$

by taking the endomorphism `padicAlgClUnitEndRingHom` of the bounded
constructible unit on $\operatorname{Spec}K$, placing it in degree zero,
and pulling it back along the structural map. This ring homomorphism is
`cupScalar`. The use of the point fixes the same coefficient convention
as `gradedHom` in `WeilConjectures.TraceFormula.PointTrace`.

For a proper $K$-scheme $P$, `compactIncl ℓ P i` takes a class in
`compactGroup ℓ P i` to its degree-$i$ representative in the cup ring.
It uses the inverse of `properCupEquiv` and then the homogeneous inclusion.

`CupScalarStatement` asserts that the image of $\sigma_X$ is central,
that $h^*\sigma_X=\sigma_Y$ for each morphism $h:Y\to X$ over $K$
between such schemes, and that

$$
\operatorname{compactIncl}_i(c x)=
\sigma_P(c)\operatorname{compactIncl}_i(x)
$$

for all proper $P$, integers $i$, coefficients $c$ and compactly supported
classes $x$ in degree $i$. The restriction to proper schemes in this last
formula permits the adjunction between pullback and direct image with
proper support.

This compatibility is a step in using the graded cohomology operations
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §§7.4–7.5, in the projective case of Proposition 7.5.1, p. 122.
The coefficient action must agree under the passage from composition in
the derived category to compactly supported cohomology.
