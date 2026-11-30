# Irreducibility of dynamic normalized induction at regular unitary twists

This module transports the Library's irreducibility theorem at regular unitary
points, `unramifiedLeviInduction_isIrreducible_of_unitary_regular`
(`ParabolicUnitaryPointIrreducibility`, Waldspurger 2003, Proposition IV.2.2(i)),
from the represented-parabolic setting to the dynamic setting of
`DynamicOppositeStandardIntertwining`. There the Levi is the literal subgroup
`levi χ` of rational points of the centralizer of a cocharacter `χ`, and the
parabolic is the dynamic parabolic of a cocharacter `ψ` with the same centralizer.
All results are derived inside the Library; no new input from the literature is
used.

## Setting

`F` is a nonarchimedean local field and `G` a group scheme over `F` with affine,
locally finite type structure morphism; `χ` is a cocharacter of `G`, and `A` is a
smooth complex representation of `levi χ` with carrier in a universe `uV`
independent of the universe `u` of `F`. `C` is a normal subgroup of `levi χ`
contained in its center, with a measurable structure, a Borel-space instance and
a Haar measure `qMeasure` on `levi χ ⧸ C`. The instance binders of the main
theorems are named (`hCN`, `mC`, `bC`, `hmu`), so that they can be supplied
explicitly.

## Equal subgroups

* `DynamicCommonLeviContinuation.continuous_projection_of_eq`: for two semidirect decompositions of equal
  triples of subgroups, continuity of one Levi projection gives continuity of the
  other. Proved by substituting the equalities.
* `isNormalizerRegular_representationOfEq`: if `M = N` as subgroups and `B` is a
  smooth representation of `N` that is regular for the literal normalizer
  (`IsNormalizerRegular`), then `representationOfEq e B`, the same action read on
  `M`, is regular. Proved by substituting the equality.

## One presentation

Section `Presentation` fixes a parabolic root presentation
`r : ParabolicRootPresentation p l a` whose Levi scheme is the canonical
`parameterScheme χ`, together with `s : Realizes χ ψ p l n`: the ranges of `p`,
`l ≫ p` and `n ≫ p` are the dynamic parabolic of `ψ`, the centralizer of `χ` and
the dynamic unipotent subgroup of `ψ`.

* `splitComponentRange_map`: if `l ≫ p` is the canonical inclusion
  `Dynamic.Affine.centralizerHom χ` and `C` is the image under
  `parameterHomeomorph χ` of the rational points of the split component `a`, then
  the identification `leviPointComparison χ ψ s` of the presentation's literal
  Levi with `levi χ` carries the range of `parabolicSplitComponentPointHom r` onto
  `C`. Both sides are ranges of homomorphisms out of the points of the split
  torus, and the two homomorphisms have the same values in `G(F)`.
* `presentation_isSquareIntegrable`: under the same hypotheses, if `A` is square
  integrable modulo `C` for `qMeasure`, then `presentationRepresentation χ ψ s A`
  is square integrable modulo the range of `parabolicSplitComponentPointHom r` for
  some Haar measure on the quotient, which carries its Borel measurable structure.
  The measure is the image of `qMeasure` under the inverse of the quotient
  isomorphism `quotientContinuousMulEquiv`; the transfer is
  `isSquareIntegrableModCentralSubgroup_comp_iff`.
* `normalizedInduction_isIrreducible_of_presentation`: let `G` be connected
  reductive, `n` a geometric unipotent radical, `l ≫ p` the canonical inclusion,
  `C` the image of the split component, `A` irreducible and square integrable
  modulo `C`, and `z` an unramified character of the parameter scheme whose
  transport `parameterTransport χ z` to `levi χ` has absolute value one and makes
  `A ⊗ parameterTransport χ z` regular for the normalizer. Then
  `UnramifiedLeviInduction (commonDecomposition χ ψ hψ) … (parameterTransport χ z) A`
  is irreducible.

  Proof. The decomposition, closedness and continuity hypotheses of the
  represented theorem for the literal subgroups of the presentation are obtained
  from the dynamic ones through the equalities `parabolicPoints_eq`,
  `leviPoints_eq` and `radicalPoints_eq`. The representation
  `presentationRepresentation χ ψ s A` is irreducible because it is a pullback
  along a group isomorphism, and it is square integrable by
  `presentation_isSquareIntegrable`. The character `characterComparison χ ψ r s z`
  takes the same values as `parameterTransport χ z` on corresponding elements,
  which gives its unitarity and, with `isNormalizerRegular_representationOfEq`,
  the regularity of the twist. The represented theorem
  `unramifiedLeviInduction_isIrreducible_of_unitary_regular` applies, with the
  published `regularSquareIntegrableJacquetMultiplicity`,
  `rationalReductiveUnimodularity`, `standardCocharacter` and
  `arbitraryParabolicQuotientCompact`. The published equivalence
  `unramifiedInductionComparison` carries irreducibility to the dynamic induction.

## The dynamic theorems

* `normalizedInduction_isIrreducible_of_unitary_regular`: let `G` be connected
  reductive, `A` irreducible and square integrable modulo `C`, where `C` is an
  actual split center (`ActualCommonLeviV3.IsActualSplitCenter χ C`), let `ψ` have
  the same centralizer as `χ`, and let `w` be an unramified character of `levi χ`
  (for `leviNormCharacters χ`) of absolute value one such that `A ⊗ w` is regular
  for the normalizer of `levi χ` in `G(F)`. Then the normalized induction of
  `A ⊗ w` along `commonDecomposition χ ψ hψ` is irreducible.

  Proof. `w` is `parameterTransport χ z` for a unique `z`. The published
  `DynamicCommonLeviPresentations.parabolicData` supplies a presentation with the
  canonical Levi model and the given split component, to which
  `normalizedInduction_isIrreducible_of_presentation` applies. The published
  `normalizedInductionLeviEquiv`, with unimodularity of the dynamic radical
  (`radical_unimodular`), passes from the Levi-normalized to the normalized
  induction.
* `normalizedInduction_isAdmissible`: for `G` connected reductive and `A`
  admissible, the normalized induction of `A` along `commonDecomposition χ ψ hψ` is
  admissible. This is `normalizedInductionFunctor_obj_isAdmissible` with the
  compactness of the quotient by a dynamic parabolic,
  `BruhatTits.dynamicParabolicQuotientCompact`.

The core statement is proved for presentation data given as variables and then
instantiated at `parabolicData`; this keeps the chosen presentation opaque in the
main argument.
