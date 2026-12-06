# Realized cuspidal coefficients on the norm-one quotient of a general linear group

For a number field \(F\) and \(n=r+1\), the canonical quotient divides out
\(\mathrm{GL}_{n}(F)\) and the positive split centre. Its norm-one model
divides out the rational points inside the adelic group of determinant
idele norm one. The measure-preserving homeomorphism from the norm-one
quotient to the canonical quotient induces the linear isometry
`canonicalToNormOneL2` by pullback.

Under the assumption that the additive adelic quotient of \(F\) is
compact, `GeneralLinearNormOneRealizedCuspidalDensityStatement` puts the
pullback of each canonical cuspidal \(L^2\) class in the closed complex
span of `normOneRealizedCuspClasses`. These are the norm-one \(L^2\)
classes whose representatives are the evaluations of vectors in
cuspidal operator realizations trivial on the positive split centre.
The evaluation uses a representative of the norm-one rational coset
and is independent of that representative by rational invariance.

The proof uses `canonicalFullAEL2CuspidalDiscreteDecomposition` to express
the cuspidal subspace as the closure of a sum of irreducible invariant
summands. For each summand, `generalLinearCanonicalCuspidalSummandRealization`
gives a linear map from realized cusp forms with dense range in that
summand. Each of these forms descends continuously to the canonical
quotient. Positive split-centre scalars belong to the subgroup defining
that quotient, so their left multiplication fixes these evaluations.
The pullback of a class in the range agrees almost everywhere with the
realized coefficient on the norm-one quotient. The inverse image of
the closed span under the pullback is closed and contains every
summand, hence contains the cuspidal subspace.

This is a norm-one consequence of the cuspidal spectral decomposition
and realization of its summands in Getz and Hahn, *An Introduction to
Automorphic Representations* (2024), Corollary 9.1.3, equation (9.5),
and Theorem 9.7.3.
