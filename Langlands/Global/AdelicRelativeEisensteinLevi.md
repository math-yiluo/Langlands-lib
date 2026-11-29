# Relative Eisenstein series on the target Levi

`NestedLeviParabolic.relativeEisensteinLeviComparison` identifies the relative Eisenstein sum at an ambient point `m k`, for `m` in the target Levi and `k` in the ambient compact, with the ordinary Eisenstein series in that Levi. The inducing function of the ordinary series is `normalizedLeviValue` at `k`, and its parameter is the restriction along `ambientParabolicHom`. The equality includes the outer half modulus at `m`. The inner Iwasawa compact must map into the ambient compact, and the ambient inducing function must be invariant under the rational points of the smaller ambient parabolic.

The intrinsic parabolic maps to the smaller ambient parabolic by the pullback defining the nested parabolic. An inner Iwasawa factorization then computes the ambient height of `m k`, using the same parabolic factor under that map. A bijection of the two rational coset spaces matches their terms up to the outer half modulus. That scalar is independent of the representative by the product formula on the rational points of the target Levi. The termwise comparison transfers summability from the ordinary series to the relative sum.

This is the defining-series comparison in Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, §4.1, p. 16, (4.1).
