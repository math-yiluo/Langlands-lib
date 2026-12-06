# The norm-one differential of the algebraic coefficients

Let `D` be central simple unitary data of rank \(n = r + 1\) over the CM
extension \(F/E\), with an arbitrary family `C` of Harris signature charts. Let
`ρ` be an algebraic representation of the similitude group over a coefficient
field \(K \subseteq \mathbb{C}\) on a \(K\)-space \(W\). The complex coefficient
system \(\mathbb{C} \otimes_K W\) carries two structures from the Library:

* `coefficientRepresentation ρ`, the action of the real points
  \(G(\mathbb{R})\);
* `coefficientLie ρ`, the action of the complexified Lie algebra
  (`SimilitudeCoefficientModule`).

This module compares them on the norm-one part, in the sense of
`IsHarrisUnitaryDifferential` (`UnitaryArchimedeanCoefficient`). Matrix
coefficients of the group action along tangent curves in the norm-one matrix
group must have the derivative given by the Lie action.

## Statements

* `unitaryCoefficientLie D C ρ` is the composite
  `(coefficientLie ρ).comp (actualUnitaryPairInclusion C).lieHom`. This is the
  coefficient Lie action restricted along the Lie part of the actual norm-one
  pair inclusion.
* `isHarrisUnitaryDifferential_coefficientLie` states that
  `unitaryCoefficientLie D C ρ` is the differential, in the sense of
  `IsHarrisUnitaryDifferential`, of
  `normalizedUnitaryCoefficientRep C (coefficientRepresentation ρ)`. The latter
  is the restriction of the real point action along the norm-one matrix group
  \(G^u \to G(\mathbb{R})\) given by `realSimilitudesHomeomorph`
  (`HarrisNormalizedCochainForms`).

There are no hypotheses on the charts or on the signature. In particular the
statement covers rank \(2\) with a single real place.

## Proof

Let \(\gamma\) be a curve in \(G^u\) with \(\gamma(0) = 1\) and tangent
vector \(X\) in the sense of `IsHarrisUnitaryTangent`. Its matrix family is
skew for the signature involution, so it lies in `HarrisUnitaryLieModel`. Let
\(X_r\) be its preimage under `normOneRealLieChart`, an element of the kernel
of the real Lie multiplier in \(\mathbb{R} \otimes_{\mathbb{Q}} A\). By
`normOneRealLieChart_complexInclusion`, the actual inclusion sends \(X\) to
\(1 \otimes X_r\).

Let \(g(t)\) be the real similitude point of \(\gamma(t)\). Its algebra
coordinate is the inverse `realMatrixEquiv` image of the matrix of
\(\gamma(t)\). Hence every real-linear functional of this coordinate has
derivative \(\ell(X_r)\) at \(0\). A norm-one matrix \(u\) has inverse
\(\sigma_{\mathbb{R}}(u)\), and \(X\) is skew. Therefore the coordinate of
\(g(t)^{-1}\) has derivative \(-\ell(X_r)\). The multiplier of \(g(t)\) is
constantly \(1\), and its derivative \(0\) equals the Lie scalar of \(X_r\)
because \(X_r\) lies in the kernel of the Lie multiplier.

These are exactly the hypotheses of `coefficientCoordinateJet_of_hasDerivAt`
(`SimilitudeExponentialJet`). Its conclusion is the coordinate jet of the
curve \(g\) with tangent point `coefficientTangentPoint (1 ⊗ X_r)`.
`hasDerivAt_pair_coefficientRepresentation` then gives the derivative
\(\ell(\mathrm{coefficientLie}\,\rho\,(1 \otimes X_r)\,w)\) of
\(t \mapsto \ell(\rho(g(t))\,w)\) at \(0\). This is the required derivative.

The private helpers record the derivative of a linear functional of the
ambient matrix along a tangent curve, the inverse formula
\(u^{-1} = \sigma_{\mathbb{R}}(u)\), the algebra coordinate of the real point
of a norm-one matrix, and the multiplier \(1\) of that point. The last two
hold by definition.
