# The Weyl section comparison data at a common source compact

This module constructs a term of
`RationalSemistandard.WeylSectionComparisonData`, the input of the
comparison of sections along the relative Weyl group that defines the
invariant families `rationalSemistandardThetaInvariantSections` of
Waldspurger (2003), VI.3. The structure asks, for every full index
`t = (P, 𝒪)`, for a cocharacter presentation of the Levi, a normalization of
the inducing representation in the dynamic presentation, the source
normalization of that datum, and the closed comparison of sections for every
compact Weyl lift to every semistandard parabolic. The construction here
takes all of these from results of the Library, at the normalization of the
source: one special maximal compact subgroup `K` for all compact pictures
and the quotient Haar measures of the Levi subgroups normalized by `K`
(I.1, printed p. 240).

All declarations are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard`.

## The inducing representation in the dynamic presentation

Let `r : CocharacterPresentation hG p` present the Levi of the semistandard
index `p` as the centralizer of a cocharacter. For a smooth representation
`A` of the intrinsic Levi `levi p`, the Library has two representations of the
dynamic Levi on the carrier of `A`: `SmoothRep.pullback r.literalLeviHomeomorph A`,
the pullback along the literal identification of the two Levi subgroups, and
`dynamicInducing r A`, the conjugation functor at the unit element. They are
not definitionally equal.

`pullbackDynamicInducingEquiv r A` is the equivalence of representations
between them whose underlying linear map is the identity of `A`. It exists
because conjugation by the unit element and the literal identification have
the same value at every point.

## The base normalization

For data `a`, `ha`, `mu` of split components and quotient measures, and a
full index `t`, let `π = base a ha mu t` be the chosen unitary representative
of the orbit. `CocharacterPresentation.leviNormalization` gives a
`LeviNormalization` of the pullback of `π`: its center is the inverse image
of the split center of the chosen Levi model, and its quotient measure is the
pullback of `mu t.1`.

`baseNormalization a ha mu hG rs t` is the same datum for
`dynamicInducing (rs t.1) π.obj`: it is `WeylSections.normalizationAt` of
that normalization, where square integrability modulo the center is
transported along `pullbackDynamicInducingEquiv` and irreducibility is
`dynamicInducing_isIrreducible`. Center, quotient measure and their
instances are unchanged.

`baseNormalization_matches` states
`WavePacketPairing.LeviNormalizationMatches hG a ha mu rs t (baseNormalization …)`:
the literal identification carries the center to the split center of the
index and the quotient measure to `mu t.1`. It is
`CocharacterPresentation.leviNormalization_matches`.

## The comparison data

`WeylSectionComparisonData.atSourceCompact a ha mu d hG rs hd hcompact hW hmu`
has type `WeylSectionComparisonData a ha mu d hG`. Its arguments are

- cocharacter presentations `rs p` of all semistandard Levi subgroups;
- `hd : ∀ p, (d p).compact = K`, a common compact for the compact data;
- `hcompact : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup`,
  which says that `K` is a maximal compact open subgroup and the compact
  subgroup of a special vertex of an apartment of the maximal split torus;
- `hW : HasWeylRepresentatives i K.toSubgroup`, which says that every element
  of the relative Weyl group has a representative in `K`;
- `hmu : ∀ p, WavePacketPairing.SourceLeviQuotientHaar a mu p`, which says
  that `mu p` gives mass one to the image of `K ∩ M` in the quotient of the
  Levi by its split center.

Its fields are

| Field | Value |
| --- | --- |
| `centralizer_le` | `WavePacketPairing.sourceTorusCentralizer_le_levi (rs p)` |
| `hasWeylRepresentatives` | `hW`, transported along `hd p` |
| `presentation` | `rs` |
| `sameCompact` | from `hd` |
| `normalization` | `baseNormalization a ha mu hG rs` |
| `sourceNormalization` | `WavePacketPairing.hasIntrinsicSourceNormalization_of_commonCompact`, from `hd`, `hcompact`, `hmu` and `baseNormalization_matches` |
| `closedSectionComparison` | the theorem `WeylSections.closedSectionComparison` |

The last field is the comparison of Lemma V.3.1 (printed p. 295) on sections:
for every compact Weyl lift, the normalized operators
\({}^{o}c_{P'|P}(s,\omega)\) form a family that is natural in the inducing
representative, is realized by an equivalence of the spaces of smooth
sections respecting the compact levels, and is unique. The condition defining
the invariant families is the one printed on p. 306.

## Use

The module `RationalSemistandardInvariantComparison` defines the structure
`WeylSectionComparisonData`; this module gives a term of it for every choice
of presentations, as soon as the compact and the measures have the source
normalization. Statements that take a comparison
`C : WeylSectionComparisonData a ha mu d hG` as a parameter, for instance
`SynthesisInverse.SynthesisInverseStatement` for Theorem VII.2.5, can
therefore be applied at such data, with `C.presentation = rs`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup `K` and the Haar
  measures normalized by it.
- V.3 and Lemma V.3.1, printed p. 295: the normalized operators
  \({}^{o}c_{P'|P}(s,\omega)\).
- VI.3, printed pp. 305–306: the space \(C^\infty(\Theta)^{\mathrm{inv}}\).
