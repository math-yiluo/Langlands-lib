# Compact Cartan formula for a local trace density of a limit

`IsCompactCartanLocalTraceDensity` combines `IsLocalRegularTraceDensity` with
`IsCompactCartanCharacterFormula` for the density restricted to \( {}^0G \).
The local trace identity tests against functions supported inside a regular
neighborhood, and the Cartan formula gives the density's values there on the
compact Cartan.

`IsLimitOfDiscreteSeries.exists_compactCartanLocalTraceDensity` establishes this
predicate on a connected group for a limit with trace-class integrated tests.
The local tensor derivative supplies a smooth compact test that agrees near the
chosen regular point with the seed character times the finite-dimensional trace.
That agreement gives a conjugation-invariant germ. On the translated compact
Cartan, the product expands into geometric exponentials indexed by a Weyl
element and a tensor weight. The radial evaluation of the right central
derivative acts on each term by the corresponding central character.

The central element has value one at the limit parameter and kills the other
central characters in this expansion. Weyl invariance and the lowest-weight
comparison leave the lowest trace weight in each Weyl summand. Its character
shifts the numerator differential from \(w(\lambda+\mu)-\rho_\Delta\) to
\(w\lambda-\rho_\Delta\), with the determinant signs and opposite-root
denominator inherited from the seed formula. The local derivative equals the
trace density at the chosen point, giving the desired Cartan formula.

This is the local trace evaluation of the tensoring argument in Knapp,
*Representation Theory of Semisimple Groups* (1986), §XII.7, printed pp. 460–467.
