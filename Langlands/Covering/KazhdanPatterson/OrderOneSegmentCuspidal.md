# Cuspidal transport and determinant twists for a degree-one cover

The module `Langlands.Covering.KazhdanPatterson.OrderOneSegmentCuspidal` works in
the cover of `GL_r(F)` by `rootsOfUnity 1 F`, which is the trivial group. There
the projection is an isomorphism of topological groups (`orderOneCoverEquiv`), and
`orderOneToLinear` transports genuine representations of the cover to ordinary
smooth representations of `GL_r(F)`.

## Declarations

- `orderOneLinearData F`: the ambient topology, valuation and local-field
  structure of `F`, packaged as `LocalFieldData.ofInstances F` for the all-field
  development (`AllFieldBZ.LocalFieldPackage.ofField F`).
- `orderOneSupercuspidal`: the transport of an irreducible genuine
  representation that is quasicuspidal (`IsKPQuasicuspidal`: all proper
  parabolic Jacquet coinvariants vanish) is an ordinary supercuspidal
  representation.
- `orderOneRealPowerCharacter_symm`: the covered character `|det|^s`
  (`kpRealPowerCharacter`) at the preimage of `g` is the ordinary character
  `determinantPowerCharacter r s` at `g`.
- `orderOneRealTwistIso`: transporting the `|det|^s` twist of a genuine
  representation gives the `|det|^s` twist of the transported representation.
- `orderOneLinearCuspidalTwist`: the `|det|^s` twist of an ordinary
  supercuspidal object.

## Proofs

**Supercuspidality.** Projection transport preserves irreducibility
(`orderOneToLinear_isIrreducible_iff`), so the transported representation is an
irreducible smooth representation of `GL_r(F)`. The criterion
`GeneralLinear.isSupercuspidal_iff_standard` asks for two things. The first is
that the transported representation is admissible. Every irreducible smooth
representation of `GL_r(F)` is admissible: this is the first conjunct of
`AllFieldBZ.CuspidalSupport.cuspidalEmbedding`, applied to the transported
representation and its irreducibility. (The second conjunct of that theorem, an
embedding into normalized induction from a cuspidal Levi representation, is not
used.) The second requirement is that the Jacquet module of every proper
standard parabolic vanishes. For a
block shape `B`, quasicuspidality makes the covered coinvariants zero, and
hence also the localized coinvariants for the trivial character
(`Jacquet.Localization.trivialEquiv`). This space is the carrier of the
normalized Jacquet functor `kpNormalizedJacquet`. The second comparison of
`orderOneParabolicFunctors`, together with `BlockShape.jacquetModuleEquiv`,
gives an injective linear map from the ordinary Jacquet module into that zero
space, so the Jacquet module is zero.

**Twists.** By `coe_kpRealPowerCharacter`, the covered character at the
preimage of `g` is the `s`-th power of the residue-normalized absolute value of
`det g`. By `residueNormalizedAbsoluteValue_eq_normalizedAbs`, this absolute
value is the normalized absolute value of the packaged data, which defines
`determinantPowerCharacter`. The identity linear map is therefore an
equivalence between the two twisted actions.

## Source

These are degree-one cases of conventions in Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*. Section 4.1
(pp. 1061 and 1063) gives the determinant character and the pullback twist
conventions. Section 5.1 (pp. 1067–1068) gives normalized Jacquet restriction.
Section 5.4 (p. 1070) defines cuspidality by the vanishing of all proper
Jacquet modules. The retained journal PDF is
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
