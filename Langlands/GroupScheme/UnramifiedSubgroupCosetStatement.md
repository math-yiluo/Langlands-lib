# Rational representatives for cosets of an integral subgroup

Write $K$ for the maximal unramified extension of a nonarchimedean local
field $F$. Let $j:H\to G$ be a morphism of affine group schemes over $F$
whose underlying scheme map is a monomorphism. Assume $G$ is locally of
finite type. Let $N$ be an integral model of $H_K$ over $\mathcal O_K$,
smooth with connected fibres, and suppose $N(\mathcal O_K)$ is stable
under $\operatorname{Gal}(K/F)$ for the action from $H$.

`UnramifiedSubgroupCosetStatement` asserts that for
$U=j(N(\mathcal O_K))\subset G(K)$ and $g\in G(K)$ satisfying
$g^{-1}\sigma(g)\in U$ for all $\sigma$, there is a $u\in U$ with
$gu$ in the image of $G(F)$. This is `HasRationalCosetRepresentatives`
for $U$.

This internal variant of `unramifiedIntegralCosetDescent` separates the
ambient group containing the coset from the subgroup in which one solves
the cocycle equation. The hypotheses on $N$ are designed to descend the
model by `IntegralModel.unramifiedSmoothModelDescent` and apply
`localUnramifiedIntegralCocycleVanishing` in $H$. In the application to
apartment transport, the subgroup can be a torus.
