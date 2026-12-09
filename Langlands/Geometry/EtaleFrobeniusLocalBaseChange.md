# Base change of local Frobenius traces

`frobeniusTwistedCoefficient` composes the second leg with Frobenius, applies the Frobenius structure along that leg, and then applies the correspondence coefficient map. At a fixed point this gives the same operator as `localOperator`. The comparison uses associativity of the inverse-image composition isomorphisms and naturality in the Frobenius structure map.

`frobeniusTwistedCoefficient_baseChange` identifies transport of the twisted coefficient with the twist of the transported data. The comparison of inverse images for the composite leg is the pasted comparison for the Frobenius and second-leg squares.

`lambdaTrace_localOperator_baseChange` applies the agreement-point trace comparison to the twisted correspondence. Commuting isomorphisms of the target, correspondence and geometric point source give `fixedPointsEquivOfIso`. It sends a point to the composite of the inverse point-source isomorphism, the point, and the correspondence isomorphism. The transported point has the same local trace, so reindexing along this equivalence proves `fixedPointSum_eq_baseChange`.
