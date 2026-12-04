# Reduction statement for the splitting of the main term

`Langlands.Global.LocalTruncatedEisensteinFamilyMainTermSplittingReductionStatement`
is the proposition

```lean
EisensteinGenericConstantTermPartsStatement →
RegularizedTruncatedInnerProductBasicStatement →
RegularizedTruncatedInnerProductFactorizationStatement →
LeviRegularizedTruncatedInnerProductSquareIntegrableStatement →
EisensteinRegularizedPairingVanishingStatement →
LocalTruncatedEisensteinFamilyMainTermSplittingStatement
```

The generic constant-term parts statement supplies the two splittings `E_Q = M_Q + ℰ_Q`
and the exponent bounds on open dense domains in the imaginary source parameters.
Each domain also guarantees membership in the relative holomorphy domains after Weyl
transport. Their excluded sets pull back to closed traces with dense complement on
the equal-center locus. Lapid takes both central components to be zero
(Proposition 1, printed p. 313). The target's equal-center locus, where the two
parameters may share a nonzero central component, extends that domain as explained
in the target's Markdown. Adding the real parts for a pair that uses at least one
remainder gives a nonzero element of the negative cone. The imaginary part of
the pair exponent is a difference, bounded by the sum of the two bounds on the
compact set of spectral parameters.

The basic properties of the regularized pairing `I_Q` allow it to be expanded
sesquilinearly on the two main parts. Its factorization expresses each term as a
Levi pairing times an exponential divided by a product of coroot pairings. In
this factor the spectral sum at zero twist uses the first parameter and the
complex conjugate of the second. General position ensures that the denominators
are nonzero for the pairs with a term induced from a proper parabolic of the Levi.
The vanishing statement for regularized Levi pairings gives zero Levi value for
those pairs in the relative holomorphy domains, with one threshold for the
retained pairs of each compact set. The square-integrable case gives the induced inner product for the remaining pairs.
Their contributions to the signed sum give `J_1(T, 0) = M(T)`.

The implication follows the computation in E. Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, Clay Math. Proc. 13
(2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`. The splitting and the
bounds come from §6, (12)–(13) and Lemma 6, printed p. 322, and Corollary 2,
printed p. 323. The regularized integrals and the square-integrable value are in
§5.1–5.2, printed pp. 319–320. Proposition 5, printed p. 323, supplies the vanishing
used in the computation of `J_1` in §7, printed p. 324.
