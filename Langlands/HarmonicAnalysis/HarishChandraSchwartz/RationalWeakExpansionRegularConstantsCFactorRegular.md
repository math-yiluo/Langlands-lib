# The constants of the regular-point weak expansion at the factor-regular twists

This module states one proposition, `WeakExpansionRegularConstantsCFactorRegularStatement`. It is
`WeakExpansionRegularConstantsOnStatement` (module `RationalWeakExpansionRegularOnPredicate`)
for one predicate on the unitary twists. The module states it and does not prove it.

The source is J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003): the proof of Proposition V.1.1, printed
pp. 289–292. The constants are the products `γ(P, s, ω) γ(G|M')` of formula (2), and the proof
shows they equal `1` by formulas (3) and (4) and the conclusion on p. 292.

## The predicate

The predicate is `cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R` (module
`RationalWeakExpansionCFactorRegularTwists`). For a unitary unramified character `χ` of the
standard Levi `M(F)`, it unfolds to

`∀ s, CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hKc hPK π χ`.

The index `s` runs over the Weyl indices `WeylIndex i ν (rootSet i ν I) (rootSet i ν I')`, and
`R.normalizer s` is the chosen lift of `s`. `CFactorRegularAt` (module
`RationalWeakExpansionCFactorRegular`) asks for two things at `χ`. The positive factor of
`c_{P'|P}(s, ·)`, the continued standard intertwining integral for the cocharacter `ζ'` and
inducing representation `π`, is regular at the parameter `x` of `χ`. The negative factor, for
`-ζ'` and the smooth dual of `π`, is regular at `x⁻¹`. Here regular means that the parameter
lies in the regular region of a continuation of the factor.

In the source, Proposition IV.2.2(ii) (printed p. 284) makes the two factors regular at every
`G`-regular point of the unitary orbit. This module does not use that proposition. The predicate
imposes the regularity directly.

## The statement

`WeakExpansionRegularConstantsCFactorRegularStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu
hRefl hCST PG hA R PM` takes the same arguments as `WeakExpansionRegularConstantsStatement`
(module `RationalWeakExpansionRegularConstants`). By definition it is

`WeakExpansionRegularConstantsOnStatement … hA R PM (cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R)`.

It has the premises of `WeakExpansionRegularConstantsStatement`:

- `π` is square integrable modulo the split centre;
- `I'` is proper;
- `K` is a special vertex compact containing the lifts `R s`;
- the lower density packages `PM s` have the common source normalization.

Then, for every `χ ∈ regularUnitaryTwists i ν I π.obj` at which the predicate holds, it takes:

- rational extensions `C s` of `c_{P'|P}(s, ·)` regular at `χ`;
- a compact-open normal basis adapted to the split component `A`;
- admissibility of the induced representation;
- a stable Casselman pairing `b` for `standardCasselmanPairingData`.

For these, any family `c` of complex numbers indexed by the Weyl indices with

`weakCasselmanTensorValue … b m' (v ⊗ ℓ) = Σ_s c_s · lowerCompactCoefficient … (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ ℓ))) m'`

for all `v`, all smooth dual vectors `ℓ` and all `m' ∈ M'(F)` satisfies `c_s = 1` for every
`s`.

## Relation to other statements

- `weakExpansionRegularConstantsOn_of_statement` (module `RationalWeakExpansionRegularOnPredicate`)
  derives `WeakExpansionRegularConstantsOnStatement … Q` from
  `WeakExpansionRegularConstantsStatement` for every predicate `Q`. With this predicate it gives
  the present statement.
- `unweightedRegularPureTensorIdentityOn_of_steps` (same module) uses the restricted constants
  statement and `WeakJacquetRegularDecompositionOnStatement` for the same predicate. It derives
  the restricted pure-tensor comparison `UnweightedRegularPureTensorIdentityOnStatement`.
- `weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary` (module
  `RationalWeakExpansionCFactorRegularTwists`) proves `WeakJacquetRegularDecompositionOnStatement`
  for this predicate from `WeakJacquetRegularOrdinaryLengthStatement`, which
  `weakJacquetRegularOrdinaryLength` (module `RationalWeakExpansionRegularOrdinaryLengthProof`)
  proves.
- `exists_dense_cFactorRegularAt_forall` (module `RationalWeakExpansionCFactorRegular`) gives a
  dense open set of unitary twists on which the predicate holds. Its hypothesis is that the joint
  convergence domain of every Weyl index has nonempty interior.
