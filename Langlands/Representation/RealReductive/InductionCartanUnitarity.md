# Isometries of normalized parabolic induction

Let $P$ be a parabolic pair of a real reductive group $G$, let $\sigma$
be a unitary Hilbert representation of its zero Levi subgroup, and let
$\operatorname{Re}\nu=0$ on the split part. Then
`normalizedInductionIsometryEquiv` gives the linear isometric equivalence
on the Hilbert space of normalized induction defined by each $g\in G$.
Its inverse acts by $g^{-1}$. The resulting preservation of the inner
product is `isUnitary_normalizedInduction_of_cartan`.

This extends the argument of `InductionUnitarity` by using
`RealReductiveGroup.modularCharacter_eq_one_of_cartan` from
`SphericalXiReflection`. The Cartan decomposition gives unimodularity
without an inner type hypothesis. No connectedness assumption is used.

For a smooth section $F$, right covariance and the formula
`norm_inducingRep_apply` give
$$
\psi(sy)=\Delta_{MAN}(s)\psi(y),\qquad
\psi(y)=\|F(y^{-1})\|^2,\qquad s\in MAN .
$$
Here the norm multiplier $e^{\rho(H)}$ squares to the modular
character at $s=m\exp(H)n$. The compact factorization integration
formula applied to $G=(MAN)K$ gives invariance of the integral of
$\psi$ over $K$ under right translation of its argument. Inversion
preserves compact Haar measure, so the squared norm of the restriction
of $F$ to $K$ is unchanged by left translation. The embedding into
$L^2(K)$ thus gives norm preservation on the dense smooth image.
Continuity extends it to the Hilbert space. The action law gives the
two inverse identities, and a complex linear isometry preserves the
inner product.
