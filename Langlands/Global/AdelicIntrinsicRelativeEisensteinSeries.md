# Relative Eisenstein series on the intrinsic outer Levi

For nested standard parabolics \(I\subseteq Q\),
`IntrinsicRelativeEisensteinSeriesStatement` identifies the normalized
outer Levi slice of the actual relative sum. The source form is invariant
under the adelic inner radical and rational inner Levi. The result is the
ordinary intrinsic Eisenstein series of the normalized source slice on
\(M_Q\), multiplied by the parameter power of the fixed relative split
point lifted to \(P_I\). The intrinsic parameter is the full restriction
along `intrinsicNestedParabolicHom`.

For the parameter twist, write an outer Levi point in intrinsic Iwasawa
coordinates for the inner parabolic. Its inner parabolic factor maps
to \(P_I\), and its inherited compact factor maps to \(K\).
The ambient height power therefore factors as the power of the fixed
outer split point times the power of the intrinsic Iwasawa height.
Functoriality of parameter powers identifies the restricted parameter.

The rational Levi embedding takes the intrinsic inner cosets to the
relative cosets in the ambient outer parabolic. Membership in the inner
rational subgroup agrees on both sides because the standard intrinsic
parabolic is the pullback to the outer Levi. Every ambient relative
coset has a Levi representative by the rational decomposition of
`NestedLeviParabolic`. The twist is left invariant under the rational
inner parabolic, so `tsum_cosetEquiv` reindexes the sum.

The outer split point commutes with the Levi. A rational representative
has trivial character logarithm and leaves the half-modulus
normalization unchanged. Apply the twist identity at each such
representative and factor the constant parameter power out of the sum.
The identity uses the unconditional sums in the Lean definitions.

This is the restriction of the relative sum appearing in Delorme
(4.1)–(4.3), with the normalization (3.5)–(3.6).
[P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107)
