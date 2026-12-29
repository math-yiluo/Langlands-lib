# Simultaneous integral lifts in the common representation

`originLiftExistence` proves [OriginLiftExistenceStatement](FacetOriginLifts.md).
Let $K$ be the separable closure of the local field, $O$ its valuation ring
and $\kappa$ the residue field of $O$. Denote the identification furnished by
the tame frame by $e\colon\kappa\simeq\bar k$.

For the given pair of charts, take the [common matrix representation](FacetOriginMatrices.md)
and choose a [neutral realization with reductive descent](FacetOriginGeneric.md).
The generic isomorphism incorporates conjugation by the chart point.
On the other side, the [field comparison](FacetChevalleyFieldComparisonProof.md)
gives a [residue comparison](FacetOriginSpecial.md) with semilinear tangent
map and compatible adjoint action. It remains to realize prescribed pairs of
points and tangent vectors by single integral lifts.

## Lifting points

`lift_point` treats a representation $\rho\colon N\to\mathrm{GL}_n$ that is
an immersion. Given an invertible matrix over a local ring, its corresponding
general linear point changes coefficients by applying the ring map entrywise.
Thus matrix identities over an injective extension and a local coefficient
map supply the two factorizations in
[localImmersionLifting](../../GroupScheme/LocalImmersionLiftingProof.md).
The resulting integral point has the required images by monicity of $\rho$.

Apply [originTorusMatrices](FacetOriginTorusMatricesProof.md) to the given
multiplicative assignment on characters. It gives one invertible integral
matrix and two torus points with the required character values. The generic
point of the neutral group is given by `genericPoint`. For the residue point,
invert the point comparison and use injectivity of $e$ on each matrix entry
to check its matrix over $\kappa$. Applying `lift_point` to the inclusion
and the residue map now gives an $O$-point. Convert it to a section by
`sectionsCoeffEquiv`. The formula `integralPointMap_eq` supplies exactly the
conjugation in the generic chart's definition of `point`.

## Lifting tangents

`lift_tangent` turns an integral matrix into a tangent vector of the general
linear group using `pointKernelLinearEquiv`. Naturality identifies its
generic image with the differential of the given generic tangent vector.
The tangent part of `localImmersionLifting` gives an integral tangent vector
whose differential has the prescribed matrix. Injectivity of the differential
of the immersion recovers the original generic tangent vector.

For `tangent_lift`, suppose a generic vector and a split residue vector have
a common integral matrix. Use `genericTangent_matrix` to apply `lift_tangent`
and `genericVector_eq` to identify the generic chart vector. Naturality of
the tangent matrix for residue reduction followed by the residue comparison
identifies the split matrix with the reduction of the integral one. Injectivity
of `Z` then identifies the split vector.

For integral toral directions, `OriginMatrices.toral` provides the matrix.
For roots, [rootMatrixPropagation](FacetRootMatrixPropagationProof.md) uses
the good characteristic and rank bounds and the two normalizations by the
same words. Its inputs are the commutator identities for `X` and `Z`,
injectivity of `Z`, common matrices on coroots and simple roots, and the
common line representatives for negative simple roots from `rootLine`.
The result supplies the required matrix for each root.
