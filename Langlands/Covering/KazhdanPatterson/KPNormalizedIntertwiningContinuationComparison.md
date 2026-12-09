# Comparison with a meromorphic continuation of the intertwining integral

The comparison uses the completed inversion ratio in Kazhdan and Patterson,
*Metaplectic forms* (1984), §II.1, p. 112. For each distinct ordered pair
of indices it takes a root-power Hecke character, its inverse at the reverse
pair, and a completed L-function. The regular locus requires every shifted
completed root value to be analytic and nonzero.

The Lean proof first establishes meromorphy of the normalization factor on
this regular locus. For a root, write its ratio as a meromorphic function
of \(z=n(\nu_i-\nu_j)\). At a given \(z_0\) a power of \(z-z_0\) clears
the pole. Pulling that identity back by the root linear form gives an
analytic numerator near the chosen parameter. The root form is nonconstant,
as witnessed by the direction \(k\mapsto k\), so the pulled-back denominator
is nonzero somewhere in every ball. Multiplication then gives meromorphy
of the entire inversion product.

The comparison takes an admissible inducing character with real exponent
\(\lambda\), an induced section \(f\), and its flat family \(F\). Suppose
\(N\) satisfies `IsKPNormalizedIntertwiningFamily` and \(M\) is a continuation
of the intertwining integral for \(f\). Each scalar evaluation of \(M\) is
meromorphic throughout \(\mathbb C^r\) in the sense of `IsMeromorphicOn`,
with holomorphic numerators and locally nonzero denominators. The evaluations
are holomorphic on one common open dense set \(T\). On the intersection of
\(T\), the strip for \(\lambda\), and the ordered-root regular locus,
`KPNormalizedFlatValueContinuationComparison` identifies
the flat twist of \(N(w)(F(\nu))\) by \(-w\nu\) with
\(R_w(\nu)M(\nu)\), where \(R_w\) is the completed inversion ratio giving the
normalization.

For sufficiently regular parameters in the dominant chamber, the scalar
normalization equation identifies \(N(w)(F(\nu))\) with \(R_w(\nu)\) times
the convergent integral. The defining equation of \(M\) identifies the
integral after removing the Weyl-transformed Iwasawa height. The Lean proof
compares the two sides at each fixed cover point using the identity theorem
for a holomorphic and a meromorphic function. The untwisted normalized
evaluations are holomorphic on the convex strip, and the sufficiently
regular dominant parameters form a nonempty open subset of it.
