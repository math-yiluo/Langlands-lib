# The source Haar measure on the split centre of a literal Levi

In the proof of Proposition VII.2.1 of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, DOI
10.1017/S1474748003000082 (printed pp. 317–318), the Fourier transform of a
wave packet is read off on the Levi `M` after Fourier inversion along the
split centre `A_M`. The measures are those of I.1 (printed pp. 238 and 240):
the Haar measure of each closed algebraic subgroup gives its trace in the
fixed maximal compact `K` mass one. So `K ∩ M` has mass one in `M`, and
`K ∩ A_M` has mass one in `A_M`. The quotient measure on `A_M \ M` is the one
compatible with these two. This module builds the Haar
measure of `A_M` for the literal Levi of the Library. It computes the mass of
`A_M ∩ M¹` under the inclusion `A_M ∩ M¹ ⊂ K`. It also identifies the
compatible quotient measure with the source quotient Haar measure
`LeviModel.sourceQuotientHaar`. Registered source:
`waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

All declarations are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure`. Fix a
semistandard spectral index `p` with literal Levi `levi p ⊂ G(F)`, a Levi
model `m`, a split component `s` of the model with `IsSplitComponent s`, and a
compact open subgroup `K` of `G(F)`. Write `A_M` for `m.splitCenter s`.

## The measure

- `splitCenterEmbedding m s` is the inclusion `A_M → levi p → G(F)`, and
  `isClosedEmbedding_splitCenterEmbedding` proves that it is a closed
  embedding (both subgroups are closed: `isClosed_levi_of_model` and
  `isClosed_splitCenter`).
- `splitCenterSourceHaar m s hs K hK` is `Haar.compactOpenHaarAlong` for this
  embedding: the Haar measure of `A_M` with `{c | c ∈ K}` of mass one. Its
  instances record that it is a regular Haar measure. It is σ-finite
  (`splitCenterSourceHaar_sigmaFinite`): `A_M` is closed in the locally compact
  second countable group `G(F)`, hence σ-compact. Since `A_M` lies in the
  centre of `levi p` (`splitCenter_le_center`), it is commutative, and the
  measure is also right invariant.
- `splitCenterSourceHaar_trace` is the mass-one property
  (`Haar.compactOpenHaarAlong_mass`).

## The mass of `A_M ∩ M¹`

`splitCenterSourceHaar_normKernel`. Assume every element of `A_M` that lies in
the common kernel `M¹ = commonNormKernel m.normCharacters` of the norm
characters of the model lies in `K`. Then the preimage of `M¹` in `A_M` has
measure one.

The preimage of `M¹` equals `A_M ∩ K`. One inclusion is the hypothesis. For
the other, `K ∩ M` (`leviLevel p K`) is a compact subgroup of `M`. A
continuous character to the positive reals is trivial on a compact subgroup
(`RankinSelberg.LastRowReduction.eq_one_of_isCompact`), so each norm
character is `1` on `K ∩ M`. The mass is then `splitCenterSourceHaar_trace`.

The hypothesis is an inclusion of subgroups of `G(F)`. The module takes it as
a hypothesis and does not prove it. The module
`RationalSemistandardSplitCenterSourceCompact` proves it when `K` is the
source compact (`mem_sourceCompact_of_mem_splitCenter`).

## The quotient measure

`exists_isCompatible_splitCenterSourceHaar`. Let `μM` be the Haar measure
`Haar.subgroupCompactOpenHaar K hK (levi p) _` of the Levi, which gives
`K ∩ M` mass one, and assume it is right invariant. Then there is a measure
`ν` on the left quotient `A_M \ M` that is compatible
(`IsCompatible`) with `μM` and `splitCenterSourceHaar`. Its image under
`normalLeftQuotientHomeomorph` is `m.sourceQuotientHaar s K hK`.

A compatible quotient measure exists because `A_M` is closed
(`compatibleMeasureExists`). `sourceQuotientHaar` is the Haar measure of
`M / A_M` giving the image of `K ∩ M` mass one
(`sourceQuotientHaar_normalized`). By
`normalizedQuotientHaar_iff_eq_weil`, a Haar measure on `M / A_M` with this
normalization is the image of the compatible quotient of two measures of
mass one on `K ∩ M` and `K ∩ A_M`. This uses that `A_M` is central and
`K ∩ M` is compact (`isCompact_leviLevel`).

## Scope

The module constructs the measure and proves the two normalization facts
above. It does not prove the inclusion `A_M ∩ M¹ ⊂ K`. It also does not
prove the Fourier inversion or the Fourier transform of a wave packet in
which these measures are used.
