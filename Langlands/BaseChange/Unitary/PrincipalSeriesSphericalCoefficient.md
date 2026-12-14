# The coefficient selecting spherical traces

For the comparison of regular elementary traces in Labesse (1990), Proposition 9, `sphericalCoefficient` assigns a complex number to each character of the upper torus. It vanishes unless the character is the norm pullback of an antidominant unramified base character. On such a pullback, it divides the prescribed value by the cardinality of the absolute stabilizer of a lift.

`CompatibleChambers` records reflection of absolute values by the norm, preservation of antidominance, equality of absolute values for antidominant characters in one orbit, and existence of compact base Weyl representatives. These properties hold for the similitude norm by the power image property of the norm, antidominant descent and the matrix description of the Weyl action. They imply that the denominator is independent of the lift.

`sum_lower` evaluates the sum of coefficients over a set of labels containing the absolute stabilizer of the antidominant base character. Only this stabilizer contributes. If the prescribed value is constant there, division by its cardinality returns that value once.

`sum_upper` treats the twisted sum over distinct fixed characters. Only characters with the same absolute value as the inducing pullback can contribute. On those characters the theorem assumes the weight equals the number of fixed labels in its fibre, as in twisted spherical separation. Summing over the fibres reduces the calculation to a sum over fixed labels. The identification with the base Weyl group turns this into the ordinary sum. The two results are conditional on constancy of the prescribed value on the indicated labels.
