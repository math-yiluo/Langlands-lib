# Iwahori invariants and torus-level invariants of Borel coinvariants

For an admissible representation of a similitude model, `iwahoriJacquetEquiv` identifies the Iwahori invariants with the torus-level invariants in the unnormalized Borel Jacquet module. This comparison gives the nonvanishing needed to detect principal series in the spherical trace argument of Labesse (1990, Proposition 9, pp. 527–528).

The proof of `fixedJacquetMap_bijective` uses the contraction and compression argument of `similitudeIwahoriPrincipalSeries`. A scalar uniformizer gives a contracting diagonal for the Borel shape. Its compressed action is injective by the involutive generators criterion for the Iwahori reflections. Thus the quotient map on fixed vectors is injective by `fixedJacquetMap_injective_of_compressedAction`. Admissibility makes the fixed space finite-dimensional, giving surjectivity by `fixedJacquetMap_surjective_of_iwahoriContraction`. Finally `iwahori_comap_T` identifies the subgroup in the target with the torus level.

`jacquetLevel_of_iwahori` transfers finite dimensionality and nontriviality along this equivalence. `jacquetLevel_of_spherical` applies it to representations with nonzero hyperspecial invariants, using the inclusion of the Iwahori in the hyperspecial group.
