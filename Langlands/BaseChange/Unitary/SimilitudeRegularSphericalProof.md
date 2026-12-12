# Regular spherical descent through proper Levis

`similitudeRegularSphericalDescentOfInputs` proves `SimilitudeRegularSphericalDescent` from `SimilitudeRegularFibreNormalization`, `SimilitudeRegularLeviFibreReduction`, `SimilitudeRegularLeviSumDescent`, and `SimilitudeRegularLeviProductMatching`, assumed for all nonzero ranks with field coefficients over the fixed local field.

At a regular elliptic element, the cocentre norm criterion selects either the elliptic matching identity or the regular nonnorm vanishing identity. In the nonnorm case the twisted representative family is empty. The proof uses the regular class description and fibre normalization to choose representatives and compatible measures.

At a nonelliptic element, fibre reduction supplies a rational conjugate that is elliptic in a proper standard Levi. Sum descent supplies the constant-term norm pair and expresses both ambient stable sums by the same relative discriminant factor times the corresponding Levi sums. The product identity uses `fundamentalLemma` for the general linear factors and the strong induction hypothesis for smaller similitude ranks. The same quotient measures and representatives are indexed over the fibres of the original element, with the reference Haar measure carried back along the centralizer isomorphism.

Fibre normalization extends this matching witness to every compatible family of measures and representatives. Haar uniqueness makes any two reference measures positive scalar multiples of one another, and the change of reference measure multiplies both stable sums by the same inverse scalar.

The local induction follows Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268, and Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), Lemme 3.7.1 and Proposition 3.7.2, pp. 90–91.
