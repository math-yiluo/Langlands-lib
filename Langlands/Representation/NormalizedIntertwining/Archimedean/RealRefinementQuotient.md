# Real irreducible blocks as quotients of the principal series of their parameter characters

## Main results

- `exists_realParameterCharacterSurjection`: let `π` be an irreducible admissible block of
  `GL_n(ℝ)` with real Langlands parameter list `ds` (`IsRealLanglandsParameter π ds`). Then
  there is a surjective linear map `A` from the `K`-finite vectors of the principal series of
  `realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character)` onto
  `π.KFinite`. The map `A` intertwines the actions of `K = O(n)` and of `𝔤 = 𝔤𝔩_n(ℝ)`.
  The principal series is induced from the concatenation, in the order of `ds`, of the ordered
  characters of the entries of `ds`. A character entry contributes itself, and an entry induced
  from a discrete series of `GL_2(ℝ)` contributes its two ordered characters
  (`realBlockCharacters`).
- `exists_realParameterLeviQuotient`: let `π` be a tuple of irreducible admissible blocks of
  shape `B` with real Langlands parameters `dss`. Then there are Levi characters `χ` and Levi
  distribution data `D` such that the character of block `i` is the position character of the
  concatenated ordered characters of `dss i`, and
  `IsCommonRealLeviQuotient χ D D (fun i => LinearEquiv.refl ℂ (π i).KFinite)` holds. So the
  Levi distribution transform of `D` maps the induced character blocks `χ.fineBlocks` onto `π`,
  blockwise.

## Auxiliary results

- `flat_realBlockCharacters`: flattening the per-entry character lists of `ds` gives the
  concatenated list `(ds.flatMap realBlockCharacters).map RealBlock.character`.
- `realPositionCharacter_parameterCharacters`: on the coordinates of the `i`th block of the
  standard shape of `ds`, the position characters of the concatenated list are those of the
  characters of the `i`th entry.
- `length_flatMap_realBlockCharacters`: the concatenated character list of `ds` has length
  `realRank ds`.
- `realParameterLeviCharacters`: the Levi characters of the standard shape of `ds`. On the
  `i`th block they are the position characters of the ordered characters of the `i`th entry.
- `singletonTwistedCharacter_parameterCharacters`: at twist zero, the singleton characters of
  the refinement of `realParameterLeviCharacters ds hr` are the position characters of the
  concatenated list.
- `realTwistedList_get_zero`: a list of real blocks is its list of entries twisted by zero.

## Proof of `exists_realParameterCharacterSurjection`

Write `C = realStandardShape ds hr` and `δ = realStandardFactors ds hr`, the blocks of the entries
of `ds`. Each entry is a block of `GL_1(ℝ)` or `GL_2(ℝ)` with a one-entry Langlands parameter
(`realStandardFactor_parameter`, using the positivity of the weights in `ds`). By
`real_singleParameter_distributionQuotient` it is a distributional quotient of the principal
series of its ordered characters. Put these distributions together as `RealLeviDistributions C`.
Then `RealLeviDistributions.isLeviQuotient` gives a Levi quotient of the induced character
blocks onto `δ`. At parameter zero:

- the induced character blocks are the principal series of the concatenated list
  (`inducedKFinite_singletons_eq_principalSeries` with
  `singletonTwistedCharacter_parameterCharacters`);
- `δ` induces to the standard module `realStandardModule n ds`
  (`inducedKFinite_realStandardSingletonBlocks`).

So the Levi transform is a surjection `Φ` from the principal series onto the standard module. It
commutes with `K` (`leviDistributionTransform_rightTranslation`) and with `𝔤`
(`IsLeviQuotient.rightDerivative`). The parameter hypothesis provides a nonzero intertwiner
`T` from the standard module to `π`. `T` is surjective because `π` is irreducible
(`IsRealStandardIntertwiner.surjective`). The map `A = T ∘ Φ` has the required properties.

## Proof of `exists_realParameterLeviQuotient`

Apply `exists_realParameterCharacterSurjection` to every block. Then
`hasPrincipalSeriesDistributionRealization_of_intertwines` turns each surjective intertwiner
into a distributional realization, using the Banach extension `realCharacterList_banachExtension`
of the principal series. Collecting these realizations as `RealLeviDistributions B` gives the
maps-to and surjectivity fields of `IsCommonRealLeviQuotient`. The comparison field holds by
definition, since both distribution data are `D` and the comparison maps are identities.

## Sources

This is the Langlands classification over `ℝ` (R. P. Langlands, *On the classification of
irreducible representations of real algebraic groups*, 1973; published in Math. Surveys
Monogr. 31, AMS, 1989). An irreducible admissible representation is a quotient of the standard
module of its Langlands data. Inducing in stages, the standard module is a quotient of the
principal series of the ordered characters, because a discrete series of `GL_2(ℝ)` is a quotient
of a principal series of `GL_2(ℝ)`. The Lean proof makes these quotient maps explicit with the
Library's distributional quotients.
