# Geometric compact supports and proper pullback

This module defines the constant-coefficient compact supports used for
the scheme cases of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Propositions 8.1.6 and 8.1.13, pp. 137–140. It uses the pro-étale
constructions of `WeilConjectures.TraceFormula.CompactPullback` and
`WeilConjectures.TraceFormula.PointTrace` in `weil-conjectures` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`.

Let $a:X\to\operatorname{Spec} K$ be separated of finite type, with
$K$ separably closed of characteristic $p>0$. For a prime $\ell\ne p$,
write $\mathbf 1$ for the monoidal unit with coefficients in
$\overline{\mathbf Q}_\ell$ (`PadicAlgCl ℓ`). The object `compactUnit`
is $Ra_!\mathbf 1$ in the bounded constructible category. The vector
space `compactGroup` in degree $i$ is
$$
\operatorname{Hom}(\mathbf 1[-i],Ra_!\mathbf 1).
$$
The negative shift is required because `gradedHom` shifts the source.
The formula computes degree $i$ cohomology at the geometric point,
where the unit of the abelian category is projective.

For a proper map $h:Y\to X$, `compactUnitMap` uses `compactPullback`
followed by the inverse of the monoidal unit isomorphism to identify
$Lh^*\mathbf 1$ with $\mathbf 1$. Applying `gradedHom` gives the linear
map `compactMap` from the group for $X$ to the group for $Y$.

`GeometricCompactStatement` states, without proof, finite dimensionality,
vanishing outside a finite set of degrees, preservation of identity maps,
contravariant composition, and bijectivity for finite universal
homeomorphisms. The finiteness assertions come from decomposition at
the point into finitely many shifts of the unit. Functoriality comes
from the composition law for proper pullback and monoidal coherence.
For a finite universal homeomorphism the adjunction unit used in the
proper pullback is invertible by topological invariance.
