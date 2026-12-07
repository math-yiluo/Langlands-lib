# Compact uniformity of the Kazhdan–Patterson continuation

`KPEisensteinUniformHolomorphyReductionStatement` asserts that
`KPCoverSmoothSectionsStatement` and `KPEisensteinHolomorphyStatement` imply
`KPEisensteinUniformHolomorphyStatement`. The proof
`kpEisensteinUniformHolomorphy_of_smoothSections` uses the Eisenstein continuation
conjunct of the first hypothesis and the scalar normalized holomorphy assertion of the
second.
It formalizes the compact uniformity used in the passage from the Eisenstein series to
its Whittaker coefficient in Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 109,
113, and §II.2, Theorem II.2.3. Page 109 describes the continuation with values in
slowly increasing functions on the rational quotient. The proof uses the formulation in
weighted Fréchet spaces from `KPCoverSmoothEisensteinMeromorphicContinuation`.

## A common numerator

Fix a section \(f\) and a parameter \(\nu_0\). The scalar Eisenstein family in the
statement and the family given by Fréchet continuation agree in the intersection of
their domains of absolute convergence. This intersection contains a parameter whose
consecutive real differences are sufficiently large, and both chamber conditions are
open. The scalar meromorphic identity theorem gives equality on the common regular
domain. Both series there are compared with the same flat family through \(f\).

For the Fréchet continuation, the smoothness of the general linear group and a
positive-size closed matrix embedding supply the data for the uniform growth space.
The map `kpCoverProjection` is continuous by the adelic comparison homeomorphism
and continuity of the covering projection. Point evaluation in the growth space
gives a holomorphic numerator \(H(\nu,g)\) with one analytic denominator \(a(\nu)\),
with nonzero germ at \(\nu_0\), for all group elements \(g\) at once. The estimate
`exists_uniform_of_isMeromorphicOn` bounds the numerator uniformly in \(\nu\) on a
neighbourhood of \(\nu_0\) for sets of bounded weight. Every compact set in the cover
has bounded weight by continuity of the adelic height and its positive constant
relation to the source norm. Each member of the numerator family is continuous and
left invariant under the rational lift. On the common regular domain of the two
continuations the numerator is \(a(\nu)E(\nu,f,g)\) where the Fréchet representative
is defined. Continuity in \(\nu\) and density extend this identity to the local
intersection with the given scalar regular domain \(U\).

## Division and normalization

At \(\nu_0\in U\), the scalar quotient \(E(\nu,f,g)\) is locally bounded for every
fixed \(g\) by its pointwise holomorphy. The lemma
`exists_uniform_extension_of_division` makes the quotient holomorphic near
\(\nu_0\) with bounds uniform on compact sets of \(g\). Where \(a\ne0\) this quotient
is continuous in \(g\) and rationally left invariant because it is a scalar
multiple of \(H\). The points with \(a\ne0\) are dense locally in \(U\).
The compact uniform bounds and the Cauchy estimate in `continuous_of_locallyUniform`
give continuity in \(g\) at \(\nu_0\). Pointwise continuity in \(\nu\) extends the
invariance identity to \(\nu_0\).

For the normalization on the closed positive chamber, each scalar meromorphic
factor at \(1+n(\nu_i-\nu_j)\) can be multiplied by a power of its argument minus
the argument at \(\nu_0\). The exponent is zero if the factor is analytic at that
argument. The product of these powers gives a holomorphic denominator \(q\) that
is nonzero on the domain where all factors are analytic, and the regularized
product is holomorphic near \(\nu_0\). Thus the normalized Eisenstein family is a
quotient with denominator \(qa\). Its numerator is bounded on compact sets of
\(g\), since the regularized product is locally bounded. The scalar holomorphic
extension in `KPEisensteinHolomorphyStatement` gives the pointwise bounds needed
to apply uniform division on the intersection of \(U\) with the analytic locus of
the factors.

At an exceptional point,
`IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor` supplies an
analytic function that agrees locally with the reciprocal of the normalizing
product. It plays the role of the regularized product with \(q=1\). The scalar
residue hypothesis supplies pointwise bounds for the normalized family through
the intersection of \(U\) with the analytic locus of the factors. Uniform
division again gives a holomorphic extension with bounds on compact sets of
\(g\). This establishes the uniform extension conditional on the given scalar
residue.

[Kazhdan and Patterson, *Metaplectic forms*](https://doi.org/10.1007/BF02698770)
