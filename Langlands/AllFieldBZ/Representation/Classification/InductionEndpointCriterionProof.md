# The endpoint criterion for essential square-integrability

`Langlands.AllFieldBZ.Classification.inductionEndpointCriterion` proves `InductionEndpointCriterionStatement` for every nonarchimedean local field package and every positive rank. For an irreducible smooth complex representation, essential square-integrability is equivalent to the following condition. In every embedding into normalized induction from irreducible blocks with scalar characters $\omega_i$, the distinct first and last blocks satisfy

$$\frac{\log|\omega_{\mathrm{first}}(\varpi)|}{n_{\mathrm{first}}}
<\frac{\log|\omega_{\mathrm{last}}(\varpi)|}{n_{\mathrm{last}}}.$$

Since $|\varpi|=q^{-1}$, the first real exponent is larger than the last. `EndpointTwist` shows that a common real determinant twist preserves this comparison.

## Necessity

Take a twist square-integrable modulo the center and choose a Haar measure on the central quotient. For an induction embedding, `EndpointNecessary` uses a nonzero normalized Jacquet map and compact averaging to construct a geometric matrix coefficient for each proper initial cut. The disjoint translates counted in `EndpointLower` force each initial product of character norms at the uniformizer to be less than one. The total product is one, so the first and penultimate cuts give the two strict signs of the endpoint logarithms. Transfer the inequality back to the original representation.

## Sufficiency

Admissibility follows from `CuspidalSupport.cuspidalEmbedding`. Twist to a unitary central character using `EndpointTwist`. For every fundamental direction the two-block cases suffice. `EndpointEigen` and `EndpointQuotient` realize each nonzero eigenvalue of compact compression, corrected by the inverse half-modulus, on an irreducible tensor quotient of the normalized Jacquet module. Frobenius reciprocity and the two-block inequality then give the strict spectral bound in `EndpointScalars`.

The factorization and lattice formulas of `EndpointChamber` turn these finitely many directions into a bound throughout the Cartan chamber. For each smooth matrix coefficient `EndpointUpper` gives decay by $\delta^{1/2+\varepsilon}$ for some $\varepsilon>0$. The cell count in `EndpointCartan` costs at most a constant times $\delta^{-1}$ in measure. Thus `EndpointCells` sums the squares over the central quotient for every Haar measure. This proves square-integrability of the twist and hence essential square-integrability. Rank one is included, with no fundamental directions and a single normalized Cartan tuple.
