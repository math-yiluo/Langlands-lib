# Compact and ordinary étale complexes on a compact space

For module sheaves on the ordinary analytic étale site,
`etaleGlobalComplex` is the derived global-sections functor into the
bounded-below derived category. It uses the same additive sections functor
and enough-injectives construction as the ordinary étale cohomology
functors. Its coefficient ring and modules use universe
`max u (v + 1) uL`, where `u` is the base field universe, `v` the atlas
point and chart universe and `uL` the point field universe. The target
derived category has an independently specified universe.
`etaleGlobalComplexHomologyIso` identifies its homology in a natural degree
with the corresponding ordinary étale cohomology.

`etaleCompactGlobalComplexIso` uses a normed extension field with the
ordinary étale point axioms and a surjective projection to the underlying
analytic space. When that space is compact, the full space is a compact
bound for the support of every section. The ordinary compact-support
inclusion is then invertible. Derive this natural isomorphism and use
full faithfulness of the inclusion of the bounded-below derived category.
The comparison is natural in morphisms of coefficient sheaves and hence
applies to a whole inverse diagram of coefficients.

The support convention is that of Berkovich, *Étale cohomology for
non-Archimedean analytic spaces* (1993), §5.1, p. 96. On a compact Hausdorff
space the compact family contains every closed support. The point-projection
formulation implements this argument for the compact-support functor on the
ordinary analytic étale site.
