# An affine chart for the normalization defect

This is the geometric reduction of the additive invariant in Ngô §5.1 used by
`NormalizationKernelStatement`. Write $\xi:Z\to Y$ for the normalization, $y$
for the structural map to $\operatorname{Spec} k$, and
$M=\operatorname{coker}(\mathcal O_Y\to\xi_*\mathcal O_Z)$. The vector space
`NormalizationDefectSections y ξ` is $Q=\Gamma(Y,M)$.

For $y$ proper and $\xi$ finite, `finite_defect` uses finite generation of
sections of the coherent module $M$ on affines and
`Modules.properCoherentCohomologyFinite` in degree zero. The comparison with
ordinary global sections gives finite dimensionality of $Q$.

For the projective pure curve, `exists_chart` takes a dense open $U$ on which
$\xi$ is an isomorphism. Its complement is finite by the dimension bound on
a nonempty curve, and is also finite if the curve is empty. Restricting the
projective morphism over the whole affine base gives an affine map to a
projective space over the integers. The ample twist on that space yields an
affine open containing the image of the finite complement. Pulling this open
back gives the required affine neighborhood $V$ of $Y\setminus U$.

`restriction_iso` writes $M$ as the direct image of a module on its
scheme-theoretic support. That support misses $U$, so the inverse images of
$V$ and $Y$ on the support agree. In particular $Q\to\Gamma(V,M)$ is an
isomorphism. The map of chart rings `chartMap` is a $k$-algebra map for the
scalar actions induced by the structure maps. On the affine $V$, exactness
of sections for the quasicoherent cokernel and surjectivity on sections of
the quotient projection give the exact sequence

$$
\Gamma(V,\mathcal O_Y)\longrightarrow\Gamma(\xi^{-1}V,\mathcal O_Z)
  \longrightarrow Q\longrightarrow 0.
$$

`exists_projection` constructs the second map by restricting scalars to $k$
and composing with the inverse of the restriction isomorphism.

The square over $Y$ obtained by changing parameters to a $k$-scheme $T$ is
cartesian by pullback pasting. Thus the induced map $\xi_T$ is an isomorphism
over $U_T$. For reduced $Y$, dominance of the normalization implies schematic
dominance. Flat base change over the field preserves schematic dominance here,
giving injectivity on sections over every open of $Y_T$ in `app_injective`.
