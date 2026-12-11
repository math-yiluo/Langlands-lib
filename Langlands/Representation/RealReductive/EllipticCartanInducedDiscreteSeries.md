# Discrete-series induction for a prescribed elliptic Cartan coefficient

`HasSquareIntegrableIdentityComponentCoefficients` asks for every Hilbert
coefficient of the inducing representation to lie in \(L^2\) on the identity
component of the norm-one group, for the Haar measure restricted from the
norm-one group. The coefficient comparison `discreteSeriesHilbertCoefficients`
gives this condition for an irreducible discrete series of that component. It
applies because the component is its own norm-one subgroup and its discrete-series
test uses the pullback of the same Haar measure.

`exists_induced_ellipticCartanDiscreteSeries` applies
`exists_induced_ellipticCartanCoefficient` to an irreducible unitary representation
with a prescribed local numerator and square-integrable coefficients. The
equivariant isometric embedding of the constituent's restriction into the
finite-index induction gives square-integrable Hilbert coefficients on the
norm-one group. The coefficient argument uses right invariance of its Haar
measure, and the same-norm unitary restriction supplies the inner-product
condition in `IsDiscreteSeries`. Trivial split action upgrades irreducibility
of the restriction to ambient irreducibility and gives the trivial split
character. The constituent's regular character retains the nonzero coefficient
of the prescribed genuine character.
