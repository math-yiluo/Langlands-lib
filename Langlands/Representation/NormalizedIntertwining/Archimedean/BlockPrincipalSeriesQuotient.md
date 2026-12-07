# Irreducible admissible blocks as quotients of principal series

The module `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient`
shows that the `K`-finite functions of an irreducible admissible block of `GL_n(ℝ)` or
`GL_n(ℂ)` are a `(𝔤, K)`-quotient of the `K`-finite principal series of a list of `n`
characters. From this it proves `PrincipalSeriesDistributionQuotientFor ℝ`. It also derives
`PrincipalSeriesDistributionQuotientFor ℂ` from `ComplexPrincipalSeriesBanachExtensionStatement`.

## Setting

A block `π : Block F n` (module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`)
is a space of smooth functions of moderate growth on `G = GL_n(F)`, stable under right
translation and right derivatives. `π.KFinite` is the space of its `K`-finite functions,
`K = unitaryCompact F n`, with the action `π.gkRep` of `K` and the action `π.gkLie` of
`ℂ ⊗_ℝ 𝔤𝔩_n(F)`. `principalSeriesRep F n χ` and `principalSeriesLie F n χ` are the same actions
on the `K`-finite functions of `principalSeries F n χ` (module
`Langlands.Representation.Archimedean.PrincipalSeriesGKModule`). Real characters are given by
`cs : List RealCharacterData`, with position characters
`realPositionCharacter (cs.map RealBlock.character)`. Complex characters are given by
`ds : List ComplexCharacterData`, with position characters `complexPositionCharacter ds`.

## Declarations

In the namespace `Langlands.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient`:

- `IsPrincipalSeriesQuotient π χ`: there is a surjective complex-linear map `B` from the
  `K`-finite functions of `principalSeries F n χ` onto `π.KFinite` with
  `B (principalSeriesRep F n χ k w) = π.gkRep k (B w)` for `k ∈ K` and
  `B (principalSeriesLie F n χ (1 ⊗ X) w) = π.gkLie (1 ⊗ X) (B w)` for real matrices `X`.
- `distributionQuotient_of_isPrincipalSeriesQuotient π hπ hχ hext hq`: let `π` be irreducible
  admissible, let each `χ_i` be continuous, multiplicative and take `1` to `1`, and suppose
  `PrincipalSeriesBanachExtension F n χ` holds for Banach spaces in `Type`. If
  `IsPrincipalSeriesQuotient π χ`, then `π` satisfies the conclusion of
  `PrincipalSeriesDistributionQuotientFor`.
- `isCharacter_units φ`: a continuous monoid homomorphism `φ` into `ℂˣ`, read as a complex
  function, is continuous, multiplicative and takes `1` to `1`.
- `realPositionCharacter_map_character_isCharacter cs i` and
  `complexPositionCharacter_isCharacter ds i`: the same three properties for every position
  character of a list of real or complex characters.
- `exists_isPrincipalSeriesQuotient_real π hπ`: for an irreducible admissible block `π` of
  `GL_n(ℝ)` there is `cs` with `cs.length = n` and
  `IsPrincipalSeriesQuotient π (realPositionCharacter (cs.map RealBlock.character))`.
- `exists_isPrincipalSeriesQuotient_complex π hπ`: for an irreducible admissible block `π` of
  `GL_n(ℂ)` there is `ds` with `ds.length = n` and
  `IsPrincipalSeriesQuotient π (complexPositionCharacter ds)`.
- `principalSeriesDistributionQuotientFor_real`: `PrincipalSeriesDistributionQuotientFor ℝ`.
- `principalSeriesDistributionQuotientFor_complex_of_banachExtension h`: if
  `ComplexPrincipalSeriesBanachExtensionStatement` holds for Banach spaces in `Type`, then
  `PrincipalSeriesDistributionQuotientFor ℂ`.

## Proof

Quotients. The functions `π.KFinite` form a `(𝔤, K)`-module under `π.gkRep` and `π.gkLie`
(`isRealGKModule_kFinite`, `isComplexGKModule_kFinite`). This module is irreducible and
admissible by hypothesis.

- For `ℝ`, the Library's quotient form of Casselman's subrepresentation theorem
  (`realPrincipalSeriesQuotient`) gives `cs` of length `n` and a nonzero intertwiner `B` from the
  `O(n)`-finite functions of `realStandardModule n (cs.map RealBlock.character)`
  (`IsRealStandardIntertwiner`). By irreducibility `B` is onto
  (`IsRealStandardIntertwiner.surjective`). The composite `B ∘ (kFiniteStandardEquiv cs)⁻¹`
  (module `RealPrincipalSeriesBanachExtension`) is the required map from the principal series.
  It is equivariant by `kFiniteStandardEquiv_realStandardRep`,
  `kFiniteStandardEquiv_realStandardLie`, `IsRealStandardIntertwiner.map_realStandardRep` and
  `IsRealStandardIntertwiner.map_realStandardLie`.
- For `ℂ`, `complexLanglandsQuotient` gives `ds` of length `n` and a nonzero intertwiner `A`
  from the `U(n)`-finite functions of `complexStandardModule n ds`
  (`IsComplexStandardIntertwining`). By definition `complexStandardModule n ds` is
  `principalSeries ℂ n (complexPositionCharacter ds)`, with the same actions. The range of `A` is
  stable under both actions (`IsComplexStandardIntertwining.map_rep`, `.map_lie`). It is nonzero,
  so by irreducibility it is everything, and `A` itself is the required map.

Characters. Each position character is either the constant `1` (past the end of the list) or
`x ↦ (d.character x : ℂ)` for a continuous homomorphism `d.character` into `ℂˣ`. Induction on
the list and `isCharacter_units` give the three properties.

Assembly. For `ℝ` the Banach extension property comes from
`principalSeriesBanachExtension_zero` if `n = 0` and from `principalSeriesBanachExtension_succ`
if `n = r + 1` (module `RealPrincipalSeriesBanachExtension`). For `ℂ` it is the hypothesis `h`
applied to `ds`. In both cases `distributionQuotient_of_isPrincipalSeriesQuotient` applies; it
unpacks `IsPrincipalSeriesQuotient` and calls `distributionQuotient_of_surjective` (module
`PrincipalSeriesBlockRealization`).

## Origin

This is the standard derivation of the distributional-quotient property: Casselman's theorem
makes an irreducible Harish-Chandra module a quotient of a principal series, and the
Casselman–Wallach extension of the quotient map (Bernstein–Krötz, *Smooth Fréchet
globalizations of Harish-Chandra modules*, Theorem 10.6 and Proposition 11.2) gives the
distribution on `K`. This follows the derivation in the Markdown of
`PrincipalSeriesDistributionQuotient`.
