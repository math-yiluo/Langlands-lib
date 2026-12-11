# Local representations for elliptic Cartan occurrence

`DiscreteSeriesRegularParameterExistenceOnFullSliceStatement` formulates the
existence clause of discrete-series parametrization for a connected group
equal to its norm-one subgroup. The discrete series realizes the prescribed
regular Harish-Chandra parameter, with the Haar measure taken on that subgroup.
This formulation uses the group itself as the domain of the representation.

`exists_ellipticCartanDiscreteSeries_of_regularDifferential` applies that
existence clause to the restricted differential of the genuine character.
Dominance and regularity identify the chosen positive system with the roots
whose pairings with the differential are positive. The discrete-series formula
therefore gives the prescribed local numerator. The split component of the
norm-one identity component is trivial, and finite-index induction gives a
discrete series modulo split center with the required nonzero coefficient.

`exists_identityComponentCartanLimit_with_prescribedNumerator` uses rank-one
limit existence for the restricted singular differential. Harish-Chandra
regularity provides a character function for the resulting irreducible unitary
limit, and the rank-one compact Cartan formula gives its prescribed local
numerator. The result retains the local limit data and the nondegeneracy of
its parameter.
