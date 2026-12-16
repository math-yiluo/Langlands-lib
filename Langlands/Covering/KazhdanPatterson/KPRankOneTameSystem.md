# Isobaric parameters for rank-one tame systems

`kpRankOneHeckeDatum χ` is the one-block isobaric datum of `RankOneHecke.cuspidal χ`, the cuspidal realization of the Hecke character on $\mathrm{GL}_1$. The field is a number field with compact additive adele quotient.

`kpRankOneHeckeDatum_parameters` identifies the isobaric parameters of a rank-one family when its top elementary coefficients agree with the finite uniformizer values of $χ$ at almost all places. For a singleton Satake multiset the Euler polynomial is $1-e_1X$. This follows by choosing a tuple and applying `elementaryCoefficient_rank`. On the automorphic side `RankOneHecke.presentation_eulerPolynomial` gives the same polynomial outside the exceptional set. The proof transports the spectral system of the cuspidal realization to the single-block datum using `IsobaricData.hasSpectralSystem_ofCuspidal_of`.

`KPTraceCoverData.rankOneTameSystem_isobaric` applies this computation to a genuine discrete summand of the rank-one cover. The top coefficient formula `exists_tameSystem_last` provides the character. `KPHasIsobaricParameters.of_eventually` allows the family in the conclusion to have a different exceptional set, assuming only that its Euler polynomials agree almost everywhere with those of the tame system. This gives the rank-one case without a lower-rank comparison.
