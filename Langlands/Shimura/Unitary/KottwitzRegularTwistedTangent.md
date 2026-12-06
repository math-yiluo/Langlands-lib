# Tangent descent at a split regular norm

`isCentralizerTangentBasis_splitTangent` proves that extending
coefficients and conjugating by \(h\) carries an ordinary
centralizer tangent basis to a twisted centralizer tangent basis.
The setting is a split chart and a point \(\delta\) for which
\(\zeta=h^{-1}\delta\tau(h)\) has exact regular norm \(x_L\) and
commutes with that norm. The forward tangent equation is the
one in `isCentralizerTangent_splitTangent`.

For the reverse direction, conjugating by \(h^{-1}\) carries a
twisted tangent vector to one at \(\zeta\). Iterating its twisted
equation over the ordered norm gives commutation of the
infinitesimal unit with \(x_L\). The split matrix commutant is
commutative under the separability hypotheses, so this unit
commutes with the unit of \(\zeta\) as well. Cancelling the latter
in the twisted equation shows that Frobenius fixes the
infinitesimal unit. Fixed coefficient descent in the tensor
product and in the scalar multiplier puts the vector over the
base field. Injectivity of coefficient extension gives the
ordinary tangent equations there. Existence and uniqueness of
basis coordinates follow from this descent and injectivity of
the tangent transport.
