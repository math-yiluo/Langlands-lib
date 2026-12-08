# Lisse single-place coefficients on the Harris point-count models

`cmHarrisPointCountLambdaCoefficients` constructs `PointCountLevelCoefficients`
on the trait model at \(v\) from the stable lattice
`cmHarrisTameLambdaLattice` at \(\lambda\mid\ell\), where \(\ell\ne p\).
Fix a hyperspecial level at \(p\) and a sufficiently small tame level \(U\).
`IntegralRepresentabilityStatement` supplies the smooth representing
schemes at small tame levels, and `IntegralLevelMapFiniteEtaleStatement`
makes their level maps finite étale. `GenericFibreComparisonStatement`
identifies the generic fibres with the rational tower. Together with
rational representability, geometric coarse rigidity and the duality
hypotheses of `cmIntegralTraitNormalTorsor`, these inputs give the
represented normal finite étale torsors.

At index \(r\), the normal level is the kernel on the lattice modulo
\(\mathfrak m_\lambda^{r+1}\). The action of the tame level is the restriction
of the algebraic representation. This identifies the quotient action with
the lattice action modulo \(\mathfrak m_\lambda^{r+1}\). The cover
comparisons in `HarrisKottwitzPointCountLambdaCovers` identify the projections,
inverse deck translations and transition maps with those of the trait models.

The lisse condition uses the original maps of the reduction diagram. For
a uniformizer \(a\) and \(m\ge n\), the transition from exponent \(m+1\)
to exponent \(n+1\) is surjective with kernel \(a^{n+1}\) times the source.
Thus each transition is the cokernel of scalar multiplication by
\(a^{n+1}\). `VaryingCoverScalarCokernel` preserves this presentation under
associated-sheaf descent, and inverse image preserves it on the closed
fibre. A basis of the finite free lattice identifies the value at index
\(n\) with a free module over the quotient by \(\mathfrak m_\lambda^{n+1}\),
giving local constancy in that form after descent and inverse image.
The stalk reduction lemma gives surjectivity and the kernel formula on
each geometric stalk of the closed fibre.
