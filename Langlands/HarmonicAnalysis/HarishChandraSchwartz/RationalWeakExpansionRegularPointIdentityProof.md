# Proposition V.1.1 at a regular orbit point

This module proves `UnweightedRegularPointIdentityStatement` (module
`RationalWeakExpansionRegularPointInputs`) as the theorem `unweightedRegularPointIdentity`.
The statement is Waldspurger's Proposition V.1.1 at a regular orbit point, unweighted, on the
compact pictures. Its premises are:

- `I'` is proper;
- `K` is the special maximal compact subgroup;
- the normalizer lifts of the Weyl indices lie in `K`;
- the common source normalization holds.

Under these premises, take a unitary unramified `χ` with `π ⊗ χ` regular, extensions `C s` of
`c_{P'|P}(s, ·)` regular at `χ`, a section `q` and `m' ∈ M'(F)`. Then the weak constant term
`(f_ω)^w_{P'}(m')` at `ω = π ⊗ χ` equals
`Σ_s (E^{M'}_{M'∩s·P} c_{P'|P}(s, ω) q_ω)(m')`. Here `c_{P'|P}(s, ω) = (C s).value` acts on the
compact picture of `q` at `χ`, and `E^{M'}` is `lowerCompactCoefficient`.

The theorem has no hypotheses beyond the data of the statement. The module also proves the
intermediate theorem `unweightedRegularPointIdentityOn_cFactorRegularTwists`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), 235–333, registered as `waldspurger-2003-plancherel`, PDF SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7` (PDF page = printed page −
234).

- Proposition V.1.1 and its proof are on printed pp. 289–292 (one-based PDF pp. 55–58).

Waldspurger's proof uses Proposition IV.2.2(ii) (printed p. 284): the c-functions are regular at
every regular unitary point. The Lean proof does not use that input. It proves the identity at the
twists where both continued signed factors of every `c_{P'|P}(s, ·)` are regular. Such twists form
an open dense set, and the identity extends to every regular twist by continuity in the twist.

## `unweightedRegularPointIdentityOn_cFactorRegularTwists`

`UnweightedRegularPointIdentityOnStatement` (module `RationalWeakExpansionRegularOnPredicate`) for
the predicate `cFactorRegularTwists` (module `RationalWeakExpansionCFactorRegularTwists`). This is
the identity of the target statement at the regular twists `χ` where, for every Weyl index `s`,
both continued signed factors of `c_{P'|P}(s, ·)` are regular at `χ` (`CFactorRegularAt` at the
normalizer lift `R.normalizer s`).

Proof. The proof is a term composing four Library theorems, each applied with
`Q = cFactorRegularTwists …`:

1. `weakJacquetRegularOrdinaryLength` (module `RationalWeakExpansionRegularOrdinaryLengthProof`)
   proves the ordinary length bound `WeakJacquetRegularOrdinaryLengthStatement`.
2. `weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary` (module
   `RationalWeakExpansionCFactorRegularTwists`) turns this bound into the weak Jacquet
   decompositions `WeakJacquetRegularDecompositionOnStatement … Q` (assertion (1) of the proof of
   V.1.1).
3. `weakExpansionRegularConstantsCFactorRegular` (module
   `RationalWeakExpansionRegularConstantsCFactorRegularProof`) proves
   `WeakExpansionRegularConstantsOnStatement … Q`. At these twists, the constants of the expansion
   along the lower coefficients equal `1` (formulas (3) and (4) of the proof of V.1.1).
4. `unweightedRegularPureTensorIdentityOn_of_steps` (module
   `RationalWeakExpansionRegularOnPredicate`) combines the decompositions and the constants into
   the pure-tensor identity `UnweightedRegularPureTensorIdentityOnStatement … Q`.
   `unweightedRegularPointIdentityOn_of_pureTensors` (same module) applies it to the compact
   picture of an orbit section.

## `unweightedRegularPointIdentity`

`UnweightedRegularPointIdentityStatement`, the target.

Proof. `unweightedRegularPointIdentity_of_cFactorRegularOn` (module
`RationalWeakExpansionRegularContinuityCFactor`) is applied to
`unweightedRegularPointIdentityOn_cFactorRegularTwists`. That theorem derives the identity at every
regular twist from the identity at the twists of `cFactorRegularTwists`, in three steps:

- `cDomainInteriorNonempty` gives each c-function domain a nonempty interior.
- `exists_dense_cFactorRegularAt_forall` then gives an open dense set of unitary twists where all
  continued factors are regular.
- The continuity reduction `unweightedRegularPointIdentityContinuity` (module
  `RationalWeakExpansionRegularContinuityProof`) extends the identity from that set.

The predicate in its hypothesis, `fun χ => ∀ s, CFactorRegularAt … χ`, is by definition
`cFactorRegularTwists …`.

The type of `unweightedRegularPointIdentity` is
`UnweightedRegularPointIdentityStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST
PG hA R PM`. Its binders match the statement's: the `BorelSpace` instance on `M(F)/C_M` is
omitted from the section variables and appears as the theorem's own binder, as in the statement.
