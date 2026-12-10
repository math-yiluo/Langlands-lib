# The differential of the relative norm and multiplier

For a central simple algebra \(B/E\), the first-order term of the reduced norm at
the identity is the reduced trace. The relative norm over a fixed field \(F\)
uses this reduced norm with coefficients in the extended center. The tensor
identification takes the perturbation \(t\otimes X\) to a scalar multiple by
\(1\otimes t\), so the coefficient of the resulting relative norm is
\(\operatorname{Trd}_{B/E}(X)\otimes t\). This is the square-zero reduced-norm
formula from `Langlands.Algebra.ReducedNormDifferential` in the coordinates of
`UnitaryPoints.tensorEquiv`.

The same calculation after restriction of scalars gives the norm component of
`restrictedNormMultiplierMap`. On the dual numbers, cancellation of the
intermediate field and the split square-zero algebra identification take
\(e\otimes(1\otimes\epsilon)\) to \(e\epsilon\) in \(E[\epsilon]\).
The image of a first-order similitude is the identity precisely when its
reduced trace and its multiplier coefficient both vanish.

The infinitesimal similitude relation gives \(X+\sigma(X)=q\cdot 1\),
where \(q\) is the multiplier coefficient. Thus the vanishing conditions over
\(\mathbb Q\) identify the directions in the kernel with
`rationalSpecialUnitaryLie`, the trace-orthogonal skew subspace. The same
calculation applies to the hermitian twist with its map to the common target.
