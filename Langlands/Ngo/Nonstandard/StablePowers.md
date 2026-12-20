# All positive powers of stable Frobenius

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–5, tests trace equality over every finite extension. `stablePowerTrace` uses powers of the same geometric Frobenius on the stable compactly supported cohomology over the original field. At exponent one this is `stableTrace`.

`stablePowerTrace_eq` applies `degreeScheme` to the trivial component character. The restricted operator in that formula is `stableFrobenius`, since both coincide on each vector with the ambient geometric Frobenius. Mapping the sum through any coefficient field identification with $\mathbb C$ yields the normalized stable degree mass for each positive degree.

Suppose an action over $E/k$ is identified by equivariant isomorphisms with the pullback action. The inclusion of the base change of $G^0$ transported through the group isomorphism is an open and closed immersion with connected source. Thus it identifies the source with the new neutral group. `neutralOrder_eq_of_baseChangeIso` compares the point counts via this isomorphism and the coefficient point equivalences. Combining the equality with `stableDegreeMass_eq_of_iso` and `stableTrace_eq` proves `stablePowerTrace_eq_of_iso`. The trace of the degree power agrees with the stable trace over $E$.

For two simply transitive geometric actions, `degreeMass_eq_of_geometricTorsors` gives equality of normalized masses under a finite surjective map of the neutral groups. Applying the power trace formula and injectivity of a coefficient identification proves `stablePowerTrace_eq_of_torsors` for every positive power. This is a scheme result and makes no assertion of purity or extension across a discriminant.
