# Henniart's datum characters with exact Weil stabilizer and weights at distance at least two

`Langlands.Global.harrisDatumCharacterRealizationExactStabilizerSpaced` (module
`Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof`)
proves `HarrisDatumCharacterRealizationExactStabilizerSpacedStatement` at
independent universes `uF`, `uE`, `uE'` and `uL`. It adds no hypotheses or
axioms; the inspected axioms are `propext`, `Classical.choice` and
`Quot.sound`.

The proof combines two proofs of the Library: that of
`harrisDatumCharacterRealizationExactStabilizer` (module
`HenniartHarrisDatumExactStabilizerProof`), for the auxiliary character, and
that of `HarrisDatum.harrisDatumCharacterRealizationSpaced_of_halfWeight`
(module `HenniartHarrisDatumSpacedProof`), for the weights.

## The auxiliary character

The lemma `exists_exactWeilStabilizer_of_unitAgreement` in
`HenniartHarrisDatumExactStabilizerProof` gives a character
`χs₀` of `F'^×` such that every character agreeing with it on norm-one units
has exact Weil stabilizer for every normalized reciprocity family: it applies
`auxiliaryCharacterFirstOrder` to the copy of `F'` in its Galois closure,
transfers Henniart's unit-norm stabilizer by `hasExactUnitNormStabilizer_congr`
and passes to the Weil side by `unitNormWeilStabilizerTransport`.

## The main theorem

`exists_exactStabilizerSpacedDatum_of_unitAgreement` realizes the spaced datum
with both prescribed unit characters. It takes the exact Weil stabilizer as a
consequence of the auxiliary unit prescription, and retains the agreement at
the auxiliary place in its conclusion. The stated theorem obtains this
prescription from `exists_exactWeilStabilizer_of_unitAgreement`.

The construction is that of `harrisDatumCharacterRealizationExactStabilizer`
with one change, the weights:

- The paired-place configuration gives four distinct places of `E` and the
  local conditions at `P` and `Ps`; the two selected places of `E'` form a set
  disjoint from its conjugate.
- The prescribed unit characters are `χ₀` at `P.v'` and `χs₀` at `Ps.v'`.
- The infinity type is `2 · regularWeights` instead of `regularWeights`; it is
  anticyclotomic and has distinct weights above each embedding (`hspacedA`,
  `hspacedD`, as in `harrisDatumCharacterRealizationSpaced_of_halfWeight`).
  `cmRegularUnitPrescription` gives a conjugate-inverse Hecke character `X` of
  infinity type `m · (2 · regularWeights)` with these unit prescriptions.
- The weight-one twist `ψ` is taken from `cmHalfWeightCharacter` when
  `[E' : E]` is even and is `1` otherwise, and `ξ = X * ψ`; `χ` and `χs` are
  the local components of `ξ` at `P.v'` and `Ps.v'` transported along `φ` and
  `φs`.
- The conjuncts of the exact-stabilizer datum are proved as in
  `harrisDatumCharacterRealizationExactStabilizer`; the exact Weil stabilizer
  comes from agreement of `χs` with `χs₀` on norm-one units, and relative
  regularity from the distinct weights.
- The spacing conjunct is `Harris.isRelativelySpaced_of_weights` applied to
  `X`, `ψ` and the bound `hdist2`: for distinct places `w ≠ w'` of `E'` above
  one place of `E`, the weights `m · 2 · regularWeights` at the two lifts
  differ by `2 · d` with `d ≠ 0` (because the weights `m · regularWeights`
  differ), so their distance is at least two. This is the computation of
  `harrisDatumCharacterRealizationSpaced_of_halfWeight`.
- The agreement of `χ` with `χ₀` on valuation-ring units follows from
  `discreteValuation_eq_one_iff`.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), §3.4, condition 3), and §3.6,
  Lemme 3, printed pp. 449 and 451 (`henniart-2000-simple-proof`).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §5.5, printed pp. 178–179
  (`henniart-2001-langlands-locale-gln-jtnb`): the theorem with multiplicity,
  under a regular infinitesimal character. The gap of at least two between the
  weights is not taken from it; it is the Library's choice of infinity type for
  regular highest weight.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), condition (4.12) in the proof of Lemma 4.7,
  printed p. 204 (`harris-1998-local-langlands`).
