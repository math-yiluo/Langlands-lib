# Transport of the finite centralizer covolume

The finite counting covolume in the regular point count uses the two local
centralizer measures at \(p\) and away from \(p\). This module gives the
measure transport used to compare that covolume with one computed from
reference centralizer factors. It applies to the volume factor in
Kottwitz, *Points on some Shimura varieties over finite fields*,
J. Amer. Math. Soc. **5** (1992), equations (19.2)–(19.5).

`finiteCentralizerCovolumeTransport` compares the total masses of two finite
adelic quotient measures compatible with counting on the rational
diagonals. It assumes an involution-preserving rational algebra isomorphism,
compactness of the source real slice, and a finite adelic ambient measure
on the target given by pushforward of the source measure.

The projection of the closed discrete rational subgroup of the adelic slice
to the finite factor is injective by injectivity of the finite rational
diagonal. Since the real slice is compact, this projection is a closed map
and identifies the rational subgroup with a closed discrete subgroup of the
finite adelic points. The finite component of
`similitudeAdelicSliceEquiv_rational` identifies the two rational diagonals.
The inverse quotient homeomorphism transports counting compatibility by
`isCompatible_map_count`. Uniqueness of the compatible source quotient
measure then gives equality of total masses.

`splitFiniteCentralizerMeasureTransport` supplies the ambient pushforward
when the measures are products of a measure at \(p\) and an s-finite
measure away from \(p\). Scalar extension of the rational algebra
isomorphism commutes with the two coefficient maps defining `localSplit`.
Under the splitting the pushforward therefore acts separately on the two
coordinates. The product measure pushforward formula identifies the result
with the product of the transported factors.
