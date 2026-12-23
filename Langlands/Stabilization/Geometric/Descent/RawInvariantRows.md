# Raw invariant rows at a fixed semisimple lift

Arthur, *A stable trace formula I*, §2, (2.4) and (2.6), give two successive operations on a raw unipotent coefficient $a_b$. First multiply by the level and ellipticity indicator and divide by the order of the rational component stabilizer. Then divide by the order of the central unit stabilizer and multiply by the lift-to-basis measure ratio. `RationalPair.rawMass` records their product at a fixed rational semisimple lift $s$.

`PairRepresentatives` relates the second coordinates of rational Jordan pairs to normalized unipotent lifts. It selects one index per simultaneous class in a specified local orbit, testing simultaneous equivalence by rational conjugation and central units. Under `RationalComponentRatioStatement`, `rows_of_pairs` identifies these representatives with the ones in `InvariantRows`.

`NormalizedRows.Distinct` assumes that locally conjugate normalized unipotent points have the same index. Under this hypothesis the projection formula in `RowProjection` has just one summand at each row label. Indeed equality of labels implies conjugacy by the detection property of the normalized lifts. Hence `aEll_of_distinct` evaluates the descendant coefficient there as $a_b r_b$, where $r_b$ is the ratio in the descendant.

`rawMass_eq` uses this value and the two stabilizer comparisons to factor each term with ratio $r_b$ as the upstairs indicator times `projectedMass`. `rawMass_sum` applies `projectedMass_sum`, then `CentralQuotient.invariantWeight_eq`. It gives the quotient indicator times the orbit sum divided by the rational component order, as in Arthur, *A stable trace formula II*, §1, (1.4). This uses the archimedean condition, hyperspecial levels, boundedness of $s$, almost everywhere integrality of its image, preservation of ellipticity, and the conjugation and measure transport hypotheses of `InvariantRows`.

This calculation takes the descendant ratio as the scalar in the raw term. Applying it to an ambient projection with different measures requires a separate comparison of the signed ratios and the raw coefficients. It does not assert existence of the rational lifts or the representatives.
