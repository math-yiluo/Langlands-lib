# Normalization of the universal linear spectral family

`LinearSpectralStrataStatement` specializes the comparison of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §5.1, pp. 90–91, to the spectral
curve of §4.4.1, p. 59. The curve $X$ is smooth, geometrically connected
and projective of relative dimension one over a field. The line bundle $D$
and positive rank $n+1$ determine the coefficient bundle. A finite type
scheme $A$ over the field represents its sections, so `evaluation X e` is
the universal section.

The incidence map forgets a root. We use the largest coefficient open over
which this whole map is étale. For a monic polynomial the geometric fibre
of the root equation there consists of simple roots. This describes the
choice of regular locus. The proposition is phrased directly with
`etaleTargetOpen` and does not assert a separate discriminant identity.
`regularBase` selects the parameters whose section meets that open, and
`Spectral.curve` uses the restriction of the universal section to this base.

The statement asserts the generically étale curve cover conditions for
this projection. It gives a universal simultaneous normalization with
projective normalized family and a separated forgetful map bijective on
geometric points. The parameter space of normalizations is of finite type
over the ground field. The number of geometric connected components of
the normalized fibres and Serre's defect are locally constant there. On
the regular base the defect has finite range, closed upper level sets and
locally closed strata of exact value.

For every geometric parameter, `SpectralPicardFormula` gives a normalization
of the actual fibre. Pullback of line bundles is essentially surjective.
The affine group of lines with a frame on the normalization has dimension
equal to the same defect. A single equivalence by frames identifies lines
and multiplicative torsors across all these fibres. The additive
isomorphism from torsor components to the integer lattice takes a torsor
to the degrees of its associated line on the normalized components.
This is the multiplicative-torsor realization of the line component
formula in `NormalizationMultidegree`. The comparison of the spectral
Picard stack with centralizer torsors belongs to §4.4.
