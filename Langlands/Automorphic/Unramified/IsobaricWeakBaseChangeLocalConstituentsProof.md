# Proof of the local constituent comparison under isobaric weak base change

The theorem `isobaricWeakBaseChangeLocalConstituents` proves
`IsobaricWeakBaseChangeLocalConstituentsStatement` at all four universe
parameters. Let `E/F` be a cyclic extension of number fields with compact
adèle quotients. Let `A`, `B` be unitary isobaric data over `F` and `C`, `D`
unitary isobaric data over `E`, with `C` a weak base change of `A` and `D`
a weak base change of `B`. Let `v` be a finite place of `F` with exactly
one place `w` of `E` above it. Suppose the constituents of `A` and `B`
have supercuspidal components at `v`, and those of `C` and `D` have
supercuspidal components at `w`. Equality of the local constituent
multisets at `v` implies equality of the local constituent multisets at `w`.
The comparison allows ramification at `v`, repeated constituents, and
constituents of different ranks.

The theorem applies `isobaricWeakBaseChangeLocalConstituents_of_pairMatching`
from `IsobaricFiniteLocalPairComparison` to the Euler matching theorem
`isobaricWeakBaseChangePairMatching`. The presentation universes of the pair
setups are the two presentation universes of the weak base changes, and all
four index types are finite types `Fin k` in `Type 0`.

1. `PairedCuspidalPresentation.exists_of_attached` in
   `IsobaricPairedCuspidalPresentations` enumerates the constituent
   occurrences of each attached isobaric datum. Each occurrence gets a
   unitary cuspidal realization with an all-place irreducible admissible
   presentation and a unitary contragredient with such a presentation.
   The aggregate spectrum of these presentations has the Euler polynomials
   of the attached system at almost all places. For two such constituents,
   `pairSetup` forms an automorphic pair setup with the standard additive
   character.

2. The pairs over `F` have the first constituent from `A` and the
   contragredient of a constituent from `B`. The pairs over `E`
   take `C` and `D` in the same way. The contragredient families are weak base
   changes of each other by `dualFamily_isWeakBaseChangeOf` in
   `IsobaricWeakBaseChangeDualFamily`, which inverts all Satake parameters.
   The Euler matching theorem gives cofinite spherical matching of the lower
   family, twisted by the powers `κ^j`, `0 ≤ j < [E:F]`, of a norm-kernel
   character `κ`, with the upper family (Arthur–Clozel, Chapter III §§2–3,
   printed pp. 199–201).

3. `AutomorphicTwistSetup.initialTwist` in
   `PairSetupInitialTwist` builds the lower setups from the actual twisted
   realizations, including their archimedean components. In particular it
   includes the sign of a norm-kernel character at a real place that becomes
   complex. At every finite place the factors of the new setup with trivial
   twisting character equal the original factors with the prescribed
   character. `cuspidalPairGlobalFunctionalEquation` supplies the engine
   inputs. `pairRankFamilyGammaOrder` uses two auxiliary characters trivial
   at infinity, following Henniart–Herb §8.16, printed pp. 180–183, to equate
   the sum of the local gamma orders at `s = 0` at `v` with the corresponding
   sum over the places above `v`. Uniqueness of `w` collapses the
   place-indexed part of the upper sum. The cofinite spherical comparison
   can exclude `v` when it is ramified.

4. For the pair with the local dual of the second constituent, the order
   at zero of the local gamma factor is `1` if the twisted first
   constituent and the original second constituent have equal rank and
   isomorphic local components. It is `0` in every other case. This is
   `AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_constituent` in
   `SupercuspidalConstituentPairGamma`, which uses the unitary supercuspidal
   pair order and local contragredient compatibility. `localPairGammaOrder`
   in `PairedCuspidalLocalComparisons` restates it in terms of the local
   classes of the constituents and the determinant twist of local classes.
   Thus `countLocalConstituentPairs_weakBaseChange` identifies the lower
   count of triples of two constituent occurrences and a matching twist
   index `j` with the upper count of agreeing pairs of constituent
   occurrences.

5. Apply this identity to the pairs `(A, A)`, `(A, B)` and
   `(B, B)`. Equality of the local multisets of `A` and `B` makes the three
   lower counts equal, so the three upper counts are equal.
   `eq_of_countLocalConstituentPairs` in `LocalConstituentPairCount` then
   gives equality of the multisets at `w`, since the sum of the squared
   differences of the multiplicities vanishes.
