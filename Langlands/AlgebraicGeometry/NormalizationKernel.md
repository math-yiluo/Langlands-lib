# Dimension of the framed Picard kernel

In the spectral comparison of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS 111 (2010), §5.1, p. 90, pullback along the
normalization has an affine kernel of dimension \(\delta\). The statement
`NormalizationKernelStatement` isolates this assertion for a reduced
projective pure curve over an algebraically closed field.

For the normalization \(\xi:Z\to Y\), the group functor retains the
trivialization after pullback. Removing this datum could change the
dimension, since an automorphism of the trivial line on \(Z\) need not
descend to \(Y\). `NormalizationKernel.Representation` requires a universal
framed line over a commutative group scheme. Every framed line over every
test scheme is isomorphic to the pullback along a unique point, using
the actual change of parameters on both schemes. There is at most one
morphism of framed lines between any two objects. The multiplication on
points classifies tensor product, and the group is affine and of finite
type over the field.

`serreDelta` uses the existing `NormalizationDefectSections` for the
**additive** quotient \(\xi_*\mathcal O_Z/\mathcal O_Y\). The proposition
asserts finite dimensionality and equates the vector space dimension with
the topological Krull dimension of a representing group. The description
of framed lines by the quotient of **units** is given separately in
`NormalizationUnitsStatement`.
