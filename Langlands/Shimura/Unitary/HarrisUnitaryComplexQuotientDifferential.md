# The complexified norm-one quotient differential

The skew projection for the signature involution is \(P(X)=(X-\sigma X)/2\).
Every complex matrix direction decomposes uniquely as \(P(X)-iP(iX)\), with
both projected matrices in the real exponential Lie model. The real
right-translation differential therefore extends complex linearly by
\(D_X=D_{P(X)}-iD_{P(iX)}\). Its preservation of the Lie bracket follows
by expanding in the real and imaginary parts and applying the real
commutator identity.

The norm-one tangent condition gives a derivative entry by entry.
Finite-dimensional matrix coordinates combine these into the ambient
matrix derivative. That direction is skew by the norm-one identity, so the
real derivative formula proves the differential condition for
the complexified action on smooth quotient functions.

The passage from entrywise derivatives to the ambient matrix derivative uses `IsHarrisUnitaryTangent.hasDerivAt_matrix`. [The real Lie model](HarrisUnitaryLieModel.md)

The complexification here splits a matrix into its skew directions. The exponential derivative on those directions also characterizes `harrisUnitarySmoothLieAction`. [The smooth Lie action](HarrisUnitarySmoothLieAction.md)
