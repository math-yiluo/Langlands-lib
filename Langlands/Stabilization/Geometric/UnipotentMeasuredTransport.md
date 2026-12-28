# Rational orbital kernels from measured unipotent series

In the change of central extension of Arthur, *A stable trace formula
II*, §2, ordinary orbital distributions can be normalized differently.
This module uses the measures of the rational unipotent series on the
two groups to compare their labels and hence the stable elliptic
indices of *A stable trace formula I*, §§7 and 10.

`UnipotentSeries.ratioAt` obtains a measure and a nonzero ratio to the
orbital basis at any specified diagonal unipotent tuple. It takes the
measure indexed by the full class of the point and changes the
representative. The lemma also handles a tuple whose component indices
are identified by the localization of a quotient map.

`BasisTransport.PullsTests` requires compatibility of height domains
and identifies the test transport with pointwise pullback.
`PullsTests.pureKernels` evaluates the two ratios at a point and its
projection, using compatibility of the rational diagonal with
projection. Proportionality of the two orbital integrals on pulled
tests gives vanishing of the lifted orbital evaluation whenever the
projected evaluation vanishes.

`EllipticTransport.measuredKernels` uses the two series selected by
the same raw invariant families. `measuredFibre` then matches the
stable elliptic labels at the identity part by `identityFibre`. The
inputs include the resolved system and its raw families, the elliptic
transport and pointwise pullback, `UnipotentRawLiftsStatement` and
`ConjugacyMeasureStatement`. The argument needs no equality of the
two chosen normalizing ratios.
