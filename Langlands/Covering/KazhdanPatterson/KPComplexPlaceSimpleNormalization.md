# Normalization of a simple intertwiner at a split complex place

`KPComplexPlaceSimpleNormalizationStatement` concerns the standard
simple-reflection integral along the upper unipotent coordinates at one
complex place. The complex general linear group is inserted by a
continuous homomorphic lift into the cover.
Integration uses twice Euclidean area on each complex coordinate. For
a smooth adelic flat family with the induced transformation law, the
integral is absolutely convergent when the real root gap is positive.
Its normalization using the reciprocal factors at \(n(\nu_i-\nu_j)\)
and \(1+n(\nu_i-\nu_j)\) is
holomorphic where \(n\) times the real root gap exceeds \(-1\). These
are the factors of the actual complex component of the Hecke root
character.

The proof removes the complex component of the evaluation point by
left multiplication with its inverse lift. This allows
`kpComplexPlaceFlatRestriction` to identify a local flat family, with
the common adelic height divided out. The local argument is the
removed component. The complex simple normalization and its
convergence theorem apply to the local family. Pulling back by the
translation from adelic deformation parameters to local exponents
and multiplying by the entire common height restore the adelic
evaluation.

`kpComplexPlaceRootWeights` supplies the complex Hecke character
presentation. The theorem `kpComplexRootExponent_re` uses the absolute
value of this character on the one-place idele of the positive unit \(2\)
to identify the real part of its exponent with \(n(\lambda_i-\lambda_j)\).
Its weight identifies the
absolute angular order in the reciprocal gamma arguments.

This is the complex-place simple-reflection contribution to the
normalization of Kazhdan and Patterson, *Metaplectic forms* (1984),
§II.1, pp. 109–112, using the complex archimedean integral in §I.6,
pp. 101–102.
