# Normalized adjacent swaps on complex pair slices

`ComplexAdjacentNormalizedLocalityStatement` compares a normalized adjacent
swap on an induction of irreducible admissible complex singleton blocks
with the rank-two swap on the associated pair slice. Both presentations
use the same nontrivial additive character \(\psi_a\) and its self-dual
Haar measure. If the ambient presentation is regular at \(s\) and the
pair presentation is regular at the associated pair parameter, their
values agree on the compact subgroup of the pair, with the ambient
output evaluated on the same right translate used to form the slice.

The only inversion in each transposition is the exchanged pair. The two
normalizing factors therefore use the same local \(L\)- and epsilon-factor
arguments, since the common shift in the pair parameters cancels in their
difference. `complex_normalizingFactors_eq` allows the same block parameters
to be used in both normalization identities.

The unnormalized numerator identity and the two normalization identities
give the cleared normalized comparison on the common nonvanishing locus
of the unnormalized denominators and the numerator of the normalizing
factor. The pair parameter map is surjective, so pulling back the pair
denominator preserves nonvanishing somewhere. Entire continuation extends
the cleared comparison to all parameters. Dividing by the two normalized
denominators gives the asserted equality at common regular points.

The scalar factors and the normalized operators are those of
Mœglin–Waldspurger, §I.1. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
