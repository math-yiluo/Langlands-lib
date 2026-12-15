# The connected discrete series of the Cayley Levi and its central sign

Let the inverse Cayley Cartan be compact. Assume the ambient group is of
inner type and the two positive systems are $S\cup\{\beta\}$ and
$S\cup\{-\beta\}$, with neither sign of $\beta$ in $S$ and the compact
coroot generator equal to the inverse Cayley normal. Take a Harish-Chandra
parameter $\lambda$ dominant for the first system. Use a parabolic pair
whose split part is that of the original Cartan.

`wallLeviConnectedParameter` restricts $\lambda$ by `wallLeviForm` and
transports the resulting form to the Cartan of the identity component
of the norm-one Levi. The Harish-Chandra condition follows from
`isHarishChandraParameter_wallLeviForm` by transport of the positive system,
dominance, the half sum, and analytic integrality. If $\lambda$ pairs
nontrivially with every root annihilating the inverse Cayley normal, the
connected parameter is regular by `isRegularParameter_wallLeviForm_iff`
and invariance of root pairings under transport. The compact Cartan gives
zero split Lie algebra, so the connected group equals its norm-one slice.
`exists_wallLeviConnectedSeries` applies `discreteSeriesParametrization`
through `fullSliceRegularParameterExistence_of_discreteSeriesParametrization`
to obtain a discrete series of this parameter for any Haar measure.

For any such series, `wallLeviConnectedSeries_sign` proves the compatibility
needed for `wallLeviRepresentation`. If the coroot sign $C$ belongs to the
identity component, it acts there by `wallResidualSign`. Indeed regularity
and dominance identify the positive roots of the parameter with the
transported Levi positive system. By `discreteSeriesParameterCentreAction`
the action is given by the Cartan character with differential equal to the
parameter minus the half sum. By `wallLeviForm_residualWeight` this is the
restriction of the residual weight. Take a logarithm of $C$ in the connected
compact Cartan. Its image by `wallLeviTangent` and $\pi$ times the compact
coroot generator exponentiate to the same ambient element. Analytic
integrality of the residual weight gives equal character values there.
