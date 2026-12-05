# Main-term splitting for truncated Eisenstein families

`Langlands.Global.localTruncatedEisensteinFamilyMainTermSplitting` proves
`LocalTruncatedEisensteinFamilyMainTermSplittingStatement`. The proof applies
`localTruncatedEisensteinFamilyMainTermSplitting_of` to the following five proofs,
in order.

1. `eisensteinGenericConstantTermParts` (module
   `Langlands.Global.AdelicEisensteinGenericConstantTermPartsProof`) proves
   `EisensteinGenericConstantTermPartsStatement`, which gives the main and remainder parts of
   both constant terms on open dense imaginary domains. The reduction combines the real parts for the three
   cross pairs in the negative cone and bounds their imaginary parts on the
   given compact set. This uses Lapid's (12)–(13) and Lemma 6 (printed p. 322)
   and Corollary 2 (p. 323).
2. `regularizedTruncatedInnerProductBasic` (module
   `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicProof`) proves
   `RegularizedTruncatedInnerProductBasicStatement`, which supplies uniqueness and
   sesquilinearity for the regularized pairing of the two main parts. This
   permits the finite expansion into pairings of individual summands.
   Lapid treats the regularized pairing in §5.2 (printed p. 320).
3. `regularizedTruncatedInnerProductFactorization` (module
   `Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof`) proves
   `RegularizedTruncatedInnerProductFactorizationStatement`, which expresses each
   summand as a regularized Levi pairing times a signed cone factor. Its
   denominator is the product of the coroot pairings of the pair exponent at
   the twist `ω`, which the reduction uses at `ω = 0`. See Lapid §5 (printed
   pp. 319–320) and the displayed computation in §7 (p. 324).
4. `leviRegularizedTruncatedInnerProductSquareIntegrable` (module
   `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableProof`) proves
   `LeviRegularizedTruncatedInnerProductSquareIntegrableStatement`, which evaluates
   the Levi pairing at zero twist on the square-integrable inducing forms,
   giving the induced inner products of the main term. See Lapid §5.2
   (printed p. 320).
5. `eisensteinRegularizedPairingVanishing` (module
   `Langlands.Global.AdelicEisensteinRegularizedPairingVanishingProof`) proves
   `EisensteinRegularizedPairingVanishingStatement`, which gives zero Levi value for
   the pairs with a summand induced from a proper parabolic of the Levi,
   outside the exceptional parameter set and within the relative holomorphy domains.
   The threshold is uniform on the retained pairs of each compact set. This is the use of
   Proposition 5 (printed p. 323) in Lapid's §7 (p. 324).

The reduction proves density on the equal-center locus after excluding the complements of the
source domains, the exceptional sets for the vanishing theorem and the denominator hyperplanes.
The source domains enforce membership in the relative holomorphy domains after Weyl transport.
At equal central components,
the ambient central projection contributes zero to the exponent of each surviving pair at
zero twist. Lapid's parameters have both central components zero (Proposition 1, printed
p. 313); the statement allows a common nonzero central component. The sign
in the cone factor cancels the alternating sign of the parabolic sum, giving
`J₁(T, 0) = M(T)` in the form required by the statement. The details are in the
[reduction proof](AdelicTruncatedEisensteinFamilyMainTermSplittingReduction.md).

The source is E. Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Clay Math. Proc. 13 (2011), pp. 309–331, registered
as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`. The definition of
the main term is the right-hand side of (2) in §3 (printed p. 313).
