# Integral diagonal weights of the Harris contragredient

In the split complex algebra the involution swaps the two matrix
coordinates at each real place, with a signature transpose. An idempotent
supported in the first coordinates therefore commutes with its
involution image, which is supported in the second coordinates.

For a matrix idempotent \(X\) in the product of first coordinates, take
\(P\) to have split coordinates \((X,0)\). The comparison of the two complex
Lie charts follows by tensor-product induction from their formulas on
the real Lie algebra. The first coordinates of the lift of \((0,X)\) are
\(X\), and its sum with its involution image is zero by the multiplier
identity. These two equations determine the lift as \(P-\sigma(P)\).

The theorem `exists_int_eigenvalue_harrisCoefficientDualMatrixLie` passes
this lift through `towerMap` to the complex algebra of the coefficient's
base change. It identifies the coefficient differential in this direction
with the tangent differential of the paired idempotent torus.
The Laurent coefficient argument in
`exists_int_eigenvalue_tangentDifferential_pairedIdempotent` gives an integer
eigenvalue for precomposition by that differential. The contragredient
action takes its negative.

The theorem `exists_harrisCoefficientDualIntegralHighestWeight` starts
with the highest-weight vector from `HarrisKottwitzDualHighestWeight` and
applies this calculation to each diagonal matrix unit at each real place.
The nonnegative integral differences of the original weight make the
resulting integer weights weakly decreasing. The shift
`harrisShiftedWeight` adds the half-sum of upper-triangular positive roots,
with coordinate \((n-1)/2-p\) for the zero-based coordinate \(p\).
This makes each sequence strictly decreasing.

The theorem `inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight`
uses the idempotent equal to the identity matrix at one real place and zero
elsewhere. The highest-weight functional has eigenvalue equal to the sum of
the weight coordinates at that place for this diagonal direction. A real
point that is scalar \(u\) at that place and identity elsewhere, with
\(u\) on the unit circle and multiplier one, has split complex matrices
\((u\,1,\overline{u}\,1)\) there. Since \(\overline{u}=u^{-1}\), these are
the coordinates of the paired idempotent point. The comparison persists
under `towerPoints`.

The paired torus character theorem evaluates the highest-weight
functional after applying this point to the coefficient. Its exponent is
the negative of the sum of the dual weight coordinates. Evaluating where the
functional is nonzero and using the coefficient's central character
identifies that power with the central character. Inversion gives the
stated formula for the inverse character.

The theorem `harrisCoefficientDualMatrixLie_placeIdentity` keeps the
central character and the product highest-weight vector, fixes a real
place \(i\), and assumes that every \(u\) on the unit circle comes from a
central real point of multiplier one whose matrices are \(u\,1\) at \(i\) and
the identity at every other place. Under these hypotheses, the identity matrix at \(i\) and zero
elsewhere acts on the whole dual coefficient as the sum of the dual
weight coordinates at \(i\) times the identity. The point comparison
above, the central character and the inverse-character formula show that
each circle point of the paired idempotent torus acts on every vector by
\(u^{-m}\), where \(m\) is the sum of the dual weight coordinates at \(i\). For a
vector \(x\) and a functional \(\ell\), `exists_laurentEval_pairedIdempotent`
gives a Laurent polynomial whose values are the \(\ell\)-coefficients of the
torus orbit of \(x\). It agrees with \(\ell(x)\,T^{-m}\) on the infinite unit
circle, hence everywhere. If some unit \(u\) acted otherwise on \(x\), a
functional nonzero on the difference would contradict this. So every
torus point acts by \(u^{-m}\), and `tangentDifferential_pairedIdempotent`
turns this into the tangent action by \(-m\), whose contragredient is \(m\).
