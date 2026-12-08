# Continuity of covering Eisenstein series in the regular region

`CoverEisensteinRegularContinuityStatement` gives continuity in the covering argument and pointwise absolute summability of the defining Eisenstein series for sufficiently regular parameters. It applies to a continuous, moderately growing inducing function invariant under the covering inducing subgroup.

The proof `coverEisensteinRegularContinuity` uses the compact-uniform summable majorant at the fixed parameter. The covering has compact neighborhoods, and the individual terms are continuous by continuity of the height powers and the covering map. The summable majorant makes their sum continuous on each compact neighborhood. Applying the same estimate to a singleton gives pointwise absolute summability.

`integrable_coverSubgroupConstantTermIntegrand` shows that taking a constant term of a continuous rationally invariant function gives an integrable integrand on the compact unipotent quotient. The lifted integrand descends continuously to the quotient. Compactness and finiteness of the normalized quotient measure give integrability there, and evaluation at the chosen representative agrees with this descended function.
