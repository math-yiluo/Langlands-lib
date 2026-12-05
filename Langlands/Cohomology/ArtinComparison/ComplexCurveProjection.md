# Finite projections of punctured complex curves

`finiteLineProjection` evaluates the image of the affine-line coordinate at
each complex point of an affine complex algebra. If the algebra is a domain
finite over \(\mathbf C[t]\) with an injective structure map,
`isFiniteBranchedCover_finiteLineProjection` proves that this projection is
closed, has finite fibres, and is a covering off a finite subset of \(\mathbf C\).

The fraction-field extension of the finite algebra is separable in
characteristic zero. This gives formal étaleness at the generic point, and the
étale locus of the finitely presented algebra contains a principal open \(D(a)\)
with \(a \ne 0\). Integrality gives a nonzero polynomial \(r\) on the affine line
whose image in the algebra is divisible by \(a\). Over the complement of the
zeros of \(r\), every complex point lies in \(D(a)\). On this principal open,
`henselianEtalePointLocalHomeomorph` gives a local homeomorphism on complex
points. The properness and fibre finiteness theorems for finite affine
point maps then promote the projection to a covering there.

`exists_finiteBranchedCover_complexPoints` applies the construction to a
complex scheme \(Y\) with `HasRelativeCurveCompactification Y.hom`. Its image in
the proper curve is an open subset missing the nonempty boundary. The theorem
`IsConnectedCurve.isAffine_of_ne_top` gives affineness, and a nonempty open
subscheme inherits integrality and smooth relative dimension one. The global
section ring thus has Krull dimension one. Noether normalization in the form
`exists_finite_inj_algHom_mvPolynomial_of_ringKrullDim_eq` gives a finite
injective algebra map from a polynomial ring in one variable. The affine
point homeomorphism transfers the projection and Hausdorffness to \(Y(\mathbf C)\)
with its classical topology. If \(Y\) is empty, the map from its empty space of
complex points satisfies the same closedness, fibre finiteness, and covering
conditions.
