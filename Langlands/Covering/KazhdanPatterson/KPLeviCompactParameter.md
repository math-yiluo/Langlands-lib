# Compact operators on genuine Levi summands

For a covered Levi and its quotient data, `KPTraceCoverData.LeviSummand` packages a closed irreducible subrepresentation of the Levi quotient L² space on which the central coefficients act by the specified genuine character. Its `action` is the restriction of right translation. Its space is complete and nonzero and the action preserves norms. `LeviSummand.Induces` asks that its localized inductions realize the given spherical parameters at almost all tame finite places outside the exceptional set.

`LeviSummand.cyclicLeviLine` assumes `Induces` and `HasCompactBlockTest` for the family of restrictions to the individual determinant-power subgroups. The compact operator criterion gives a simultaneous nonzero vector in the summand. The inclusion into the full L² space is a bounded intertwiner for each restricted action. Thus `HasFiniteCyclicCoefficients.map` transfers the coefficient property to the full space, as required in `HasCyclicLeviLine`.

`KPLeviParameter.of_compactLeviTest` applies `KPLeviParameter.of_cyclicLeviLine` for a proper block shape under Mezo's Assumption 1, compactness of the additive adelic quotient, and bicontinuous finite completion identifications. This is a derived criterion. It assumes the compact operator and local induction hypotheses on the same summand.
