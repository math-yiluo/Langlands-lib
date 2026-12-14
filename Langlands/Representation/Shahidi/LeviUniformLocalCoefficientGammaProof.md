# Uniform comparison of the Levi local coefficient and the JPSS gamma factor

`Langlands.Shahidi.leviUniformLocalCoefficientGamma` proves `LeviUniformLocalCoefficientGammaStatement` for independent universes of the field and the representations. For a character of conductor zero, choose **both** scalar measures to be the given self-dual measure $\nu$. The intertwining integral and the two Levi-stabilized Jacquet integrals then use the corresponding products of $\nu$ on the three matrix spaces. With $r=m+1$ and $\omega$ the central character of the second representation, the resulting identity is

$$
C_\chi(s,\pi_1\otimes\pi_2)=\omega(-1)^r\,\gamma(s,\pi_1\times\widetilde\pi_2,\psi).
$$

The comparison is Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), Theorem 5.1, printed p. 103. The order of the measure and representation choices is important here, as on p. 68. The conventions for the defining equation are on p. 72. The Jacquet integrals in this formulation use truncations stable under a sufficiently large compact open subgroup of the upper unipotent of the Levi.

## Obtaining the common normalization

The proof uses `selfDualComparisonAgainstAll` in a universe closed under the required parabolic inductions. Two features of its derivation explain the uniformity of the result.

1. `SupercuspidalSelfDualComparison` uses the equal-rank and adjacent-rank comparisons and an induction starting in rank one. After reflection, the equal-rank result for a fixed first supercuspidal block gives a single positive discrepancy $t$ for all generic second blocks of that rank. The preceding diagonal case controls the normalization in the adjacent comparison. This gives a second block one rank smaller with discrepancy one. As in the character padding argument of Shahidi (1984), Lemmas 5.1–5.2 and Proposition 5.3, pp. 104–106, one chooses characters in generic position. Here `ComparisonScalarPadding` also tracks the scalar. Cancellation against the smaller block gives characters of discrepancy $t$. A generic product of $r$ such characters forces $t^r=t$, hence $t=1$ for $r\ge 2$. Padding and cancellation now give the smaller ranks. Reflection gives both orders of supercuspidal pairs.
2. The reduction to supercuspidal pairs uses multiplicativity on both sides, as on pp. 103–104 of Shahidi (1984). For the local coefficient the relevant product formulas are in Shahidi, *On certain L-functions* (1981), pp. 309–310, 336 and 339–340. For gamma factors see Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions* (1983), Theorem (3.1), pp. 404–405. In Lean, `hasGenericBinaryEmbedding` embeds a generic nonsupercuspidal second block into the normalized product of two smaller generic blocks. `selfDualLeviPairComparison_of_embedding` passes the coefficient identity to this subrepresentation and the gamma identity to the corresponding quotient on smooth duals. The two central-character signs multiply. Strong induction first handles a supercuspidal first block. Reflection with the negated character then supplies the supercuspidal tests for an arbitrary first block, so the same induction applies again.

## Returning to the original carriers and measures

The proof chooses the measures before introducing $\pi_1,\pi_2$. It lifts both carriers to `max uF uV` by `uliftRepresentationEquiv`. Genericity and the specified central character transport along these equivalences. The all-ranks result on the lifts supplies two rational functions and their signed equality.

`leviShahidiLocalCoefficientExistence` supplies a nonvanishing test on the original spaces for precisely the chosen measures. The existence result corresponds to Shahidi (1981), Theorem 3.1, p. 333, and Shahidi (1984), p. 68. The theorem `isLeviShahidiLocalCoefficient_of_equiv` uses that test to descend the lifted coefficient. The symmetric gamma factor descends by invariance under equivalences, reversing the smooth contragredient equivalence on the second block. Both rational functions and the sign are unchanged.

Finally, `leviUniformLocalCoefficientGamma_iff_rectangular` obtains the equal-rank clause. In each required rank `exists_equalRankGeometricNormalized` realizes the chosen rectangular measures as the three measures of a single geometric datum, using the normalization of Shahidi (1984), pp. 73–77. Its measure equalities work simultaneously for every pair in that rank.
