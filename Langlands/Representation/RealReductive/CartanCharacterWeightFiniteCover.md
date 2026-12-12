# Character-weight integrability from a finite Cartan cover

`IsThetaStableCartanCover` records a family of theta-stable Cartans
whose regular conjugates cover the regular locus of the norm-one group.
For connected real points, conjugating a finite family of Cartan
representatives to theta-stable Cartans gives a finite cover. The
regular locus has full Haar measure, so integrability on the strata
of a finite cover gives integrability on the group.

The character-weight comparison assumes polynomial growth of the
discriminant-normalized regular character, uniform normalized absolute
orbital bounds for a spherical weight on each Cartan, and a length
comparison along each orbit. The orbital exponent may depend on the
Cartan. The proof sums the nonnegative exponents of the representatives
and adds the character growth exponent, the ambient Lie dimension and
one. On each Cartan the difference between the resulting exponent and
the local orbital exponent gives power decay of the normalized absolute
orbital integral. The decay exponent exceeds the character growth
exponent by more than the dimension of the split Cartan factor. The Weyl
pushforward then gives integrability on that Cartan stratum.

In split rank at most one, the order-zero bound from
`InvariantIntegralRegularityRankOneStatement` gives the orbital input
by the positive majorants in `SphericalXiWeightMajorants`. The proof
chooses compatible measures on each Cartan and its quotient and uses
the length comparison from `CartanLengthConjugation`. Given the
polynomial character estimate, this proves integrability of the
character against one sufficiently decaying spherical weight.

The orbital and character bounds used in the Weyl comparison are
motivated by Harish-Chandra, *Discrete series for semisimple Lie
groups II* (1966), Theorems 5 and 7 and the corollary of Theorem 7,
printed pp. 32 and 38–39. The length comparison is the one used in
Wallach, *Real Reductive Groups I* (1988), Corollary 8.6.3, printed p. 322.
