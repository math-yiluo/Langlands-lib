# Rational coefficient systems extending Clozel's coefficient system

The theorem `clozelRationalCoefficient` proves
`ClozelRationalCoefficientStatement D C`. It uses the paired matrix factors
of Clozel's complex similitude group (Clozel, *Publ. Math. IHÉS* 73 (1991),
§5.2, equation (5.7)) to construct the coefficient system over number fields.

Let \(\Phi\) be the Harris CM section. The proof takes \(K_0 \subset \mathbf C\)
and a paired split chart from `cmNumberFieldSplitChart`. The central
character of the factor \((i,\mathrm{true})\) is \(\Phi(i)\).
The totally complex quadratic extension \(F/E\) supplies the CM field
instance, and the finite-dimensionality of \(A\) over \(F\) gives finiteness
over \(\mathbf Q\) by restriction of scalars.
For \(K\) with \(\iota:K_0\to K\) and \(j:K\to\mathbf C\) satisfying
\(j\circ\iota=j_0\), the proof extends this chart to \(K\) and constructs
`splitHighestWeightAction` there. It takes the highest weight
\(\kappa_i=\mathrm{clozelCoefficientWeight}(\Phi,wt)_i\), with polynomial
exponents given by `weightExponents` and determinant shifts \(c_i\) by
`weightShift`.
The resulting weight is \(\kappa_i\). The action on the true factors is
irreducible over the algebraic closure of \(K\). Strict decrease of every
\(\kappa_i\) gives regular highest weight by the paired-chart criterion.

The real scalar similitude \(t\) maps to the image of \(t\) in the complex
tensor algebra. Its projection in each true factor is the same scalar
matrix. The scalar formula `hwTwist_scalar` gives the character \(t^w\) on
the coefficient module, with \(w\) the sum of the polynomial degree and
the determinant contributions \(n c_i\).

The equation \(j\circ\iota=j_0\) carries the central-character formula of the
chart over \(K_0\) to the complex chart obtained from \(K\).
`exists_cmChart_conjugation` then relates each true factor by inner
conjugation to the corresponding Harris matrix coordinate. The induced
change of basis on the coefficient module is the composition of the split
tensor coordinates with the twisted polynomial action of these conjugating
matrices. `splitHighestWeightAction_differential` and
`hwTwistLie_conjugation` identify the differential in this basis with
`hwTwistLie` on the Harris unitary Lie algebra coordinates.

The proof transports Lie irreducibility and the polynomial highest vector
through this basis. The upper triangular formula gives annihilation by
strictly upper triangular matrices and the diagonal character of
\(\kappa_i\). The witness \(\xi\) is the restriction of
`cmHarrisAlgebraicDifferential` along `harrisUnitaryLieInclusion`.
`cmHarrisCoefficientCentralWeights` supplies a certified differential, and
`eq_cmHarrisAlgebraicDifferential` identifies it with the algebraic one.
Its unitary restriction supplies the compatibility required for
`IsClozelCoefficient`.
