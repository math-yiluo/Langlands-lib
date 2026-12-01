# The regular-point weak expansion from regularity of the continued c-factors

This module proves one theorem,
`unweightedRegularPointIdentity_of_cFactorRegularOn`. It specializes the continuity
reduction `unweightedRegularPointIdentityContinuity` (module
`RationalWeakExpansionRegularContinuityProof`) to one predicate on the unitary unramified
characters `χ` of `M(F)`:

`Q χ = ∀ s, CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hKc hPK π χ`.

Here `s` runs over the Weyl indices of the representatives `R`. `CFactorRegularAt` (module
`RationalWeakExpansionCFactorRegular`) says that both continued signed factors of the
c-function `c_{P'|P}(s, ·)` are regular at the parameter of `χ`.

## Statement

Fix the data of `UnweightedRegularPointIdentityStatement`: a connected reductive `G` with a
maximal split torus and a generic cocharacter, standard Levi subgroups `M = M_I` and
`M' = M_{I'}` with standard cocharacters `ζ`, `ζ'`, a compact open subgroup `K` with an
Iwasawa pair `hPK`, a split component `sc` of `M` (`hs`), an irreducible admissible
representation `π` of `M(F)` that is square integrable modulo the split center (`hsq`, with
Haar measure `mu`), the relative root reflection and central split torus statements `hRefl`,
`hCST`, the density packages `PG` and `PM s`, the compatible split component `hA` of `M'` and
the representatives `R`.

Hypothesis `hOn`: the statement `UnweightedRegularPointIdentityOnStatement` (module
`RationalWeakExpansionRegularOnPredicate`) for the predicate `Q` above. This is the
regular-point identity of Proposition V.1.1, assumed only at the regular twists `χ` at which
every continued c-factor is regular.

Conclusion: `UnweightedRegularPointIdentityStatement`, the same identity at every regular twist.

## Proof

After introducing the premises `hprop hspec hlift hN` of the conclusion:

1. For each Weyl index `s`, the domain of the c-function has nonempty interior. This is
   `cDomainInteriorNonempty`, applied with the normalizer representative `R.normalizer s`,
   `R.levi_le s`, `hKc`, `sc`, `hs`, `π`, `mu`, and the premises `hsq`, `hspec` and `hPK`.
2. `exists_dense_cFactorRegularAt_forall` turns these into an open dense set `U` of unitary
   unramified characters on which `Q` holds. It also uses `hCST`, `sc` and `hs`.
3. `unweightedRegularPointIdentityContinuity` with `Q`, `U` and `hOn` gives the conclusion at
   the premises `hprop hspec hlift hN`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234). Proposition V.1.1 and its proof are on printed pp. 289–292. The proof uses Proposition
IV.2.2(ii) (printed p. 284), which says the c-functions are regular at every regular unitary
point. This module replaces that input with two facts. The continued c-factors are regular on an
open dense set of unitary twists, and the identity extends by continuity in the twist.
