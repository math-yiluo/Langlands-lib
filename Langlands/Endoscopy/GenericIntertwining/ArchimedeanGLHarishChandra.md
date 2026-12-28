# Harish-Chandra modules and Langlands lists for Hilbert GL representations

`exists_realHilbertParameter` and `exists_complexHilbertParameter` give
[Langlands lists](ArchimedeanGLFactorParameters.md) for every irreducible
unitary Hilbert representation of $\mathrm{GL}_n(\mathbb R)$ and
$\mathrm{GL}_n(\mathbb C)$, respectively. The motivation comes from the GL
factors of the inducing data in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[§§1.7 and 2.5](https://arxiv.org/abs/2410.13504). These results give
existence without any bound on the real parts of the exponents.

## Comparison of the compact-finite modules

Work over a real or complex scalar field with the matrix group realized by
the identity embedding into the units. Assume that the maximal compact is
`unitaryCompact` and that the Hilbert action is admissible. By
`harishChandraSpace_eq_kFiniteVectors` the Harish-Chandra space for the
underlying Fréchet representation consists of all compact-finite vectors.
By `isSmoothVector_of_normCompactFinite` these vectors also have smooth
orbit maps for the matrix manifold structure. Thus `smoothFiniteEquiv`
identifies the two spaces by the identity on the ambient Hilbert space.

`lieDerivativeFrechet_eq_matrix` compares the derivative defined by the
limit of difference quotients with the manifold derivative. The real
reductive exponential maps to the matrix exponential, so the chain rule
and `hasMFDerivAt_generalLinearRealExp` compute the limit at zero.

Given an infinitesimally equivalent function block, `block_irreducible`
pulls any invariant submodule back along the composite of the two
linear equivalences. Compact stability follows from right translation.
For Lie stability the comparison of derivatives treats real tangent
vectors, and linearity and tensor product induction handle the
complexification. The [irreducibility criterion](../../Representation/RealReductive/AdmissibleFiniteVectorsSmoothProof.md)
then gives zero or the entire space. Surjectivity of the composite
transfers this dichotomy to the block.

## Obtaining the lists

An irreducible unitary action is admissible by
`isAdmissible_of_isIrreducible_isUnitary`. Pairing with a nonzero vector
gives a nonzero functional and hence the [coefficient block](ArchimedeanGLCoefficient.md).
The preceding argument gives irreducibility, while `block_admissible`
gives admissibility. For the two concrete general linear groups the
Cartan fixed subgroup is exactly `unitaryCompact` by the dagger criterion.
The real and complex [block parameter theorems](../../Representation/NormalizedIntertwining/Archimedean/BlockParameterExistence.md)
now apply to the resulting functions.
