# Proof of invariance of spectral counts

`characterSpectrum` proves `CharacterSpectrumStatement` by comparing the weak eigenrows of $\rho$ and of its twist $\pi=\chi\rho$ before counting.

## Smooth eigenrows

The private lemma `smoothEigenrow_twist` shows that a smooth eigenrow of $\rho$ along norm-one directions is a smooth eigenrow of $\pi$ with the same eigenvalue. On the infinite adelic group points, every coefficient `twistedOrbit` of $\pi$ is the coefficient of $\rho$ multiplied by the scalar function $c(x)=\chi(x)$, read through `ofInfinite`. This factor is smooth: composed with the inclusion of the circle into the complex units it is a continuous homomorphism, hence smooth by `LinearLieGroup.finiteDimensionalUnitHomSmooth`. The product of two smooth complex functions is smooth, so the coefficients of $\pi$ are smooth.

Where `ofInfinite x` lies in `normOneSubgroup`, the character equals one and the two coefficients agree. Along each norm-one direction, `orbitD_twice_eq_of_normOne` then gives equality of the second derivatives at the identity. Together with the agreement at the identity itself, this gives equality of the elliptic values, hence the eigenvalue identity for $\pi$.

For the reverse implication the same lemma is applied to the inverse character $\chi^{-1}$, which is continuous and trivial on the norm-one subgroup: twisting $\pi$ by $\chi^{-1}$ returns $\rho$.

## Discrete parts, fixed vectors and blocks

Every $\chi(g)$ is a nonzero scalar, so a subspace is invariant under $\pi$ exactly when it is invariant under $\rho$. By `isIrreducibleSubrepresentation_characterTwist_iff` the irreducible subrepresentations coincide, and with them the discrete parts.

For a compact open subgroup $U$ of the finite adelic points, its image `finiteLevel U` is compact by `finiteLevel_compact`. It is therefore contained in the norm-one subgroup by `compactSubgroup_le_normOneSubgroup`, so $\chi$ is trivial on it. Then `characterTwist_fixed_iff` identifies the fixed vectors of $\pi$ and $\rho$ in the common discrete part.

The block `discreteEigenblock` is the intersection of this fixed space with the smooth eigenblock, so the blocks of $\pi$ and $\rho$ coincide at every scalar. `EigenrowBound` depends on the representation only through these blocks, so the bounds hold for $\pi$ exactly when they hold for $\rho$, for all constants $C$ and exponents $b$.

## Counted spectra

Given a counted discrete spectrum $S$ for $\rho$, the proof builds one for $\pi$ with the same number $n$ of directions and the same directions $X$. At each compact open level it keeps the norm-one direction proofs and the block function of $S$. The membership criterion carries over by the equality of fixed spaces and the eigenrow equivalence above. Completeness carries over by the equality of fixed spaces. Orthogonality, finite dimensionality, the constant, the exponent and the polynomial count are reused unchanged. The required equalities of directions, blocks, constants and exponents then hold by definition.
