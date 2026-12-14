# Comparing the first-block line to a dual split chart

`blockSwapSourcePacket` evaluates the compact height packet for the centred first-block chart $E$ on the chosen representative of a norm-one rational quotient point. This is the representative convention of the compact Gram formula.

## Derivation

`exists_relativeParabolicSplitPoint_characterLog_ne_zero` uses a one-coordinate spectral chart dual to a surjective split height coordinate. Choose a point with height one. If its character logarithm were zero, the duality pairing at one would vanish, contradicting the nonzero squared norm of the unit coordinate.

For two blocks, `relativeBlockParameter_add_two` computes that the two centred block characters sum to zero. If $E(1)$ vanished, both would vanish. The height detection theorem `characterLog_relativeParabolicSplitPoint_eq_zero` of `GeneralLinearStandardFamilyBlockHeights` would then force every relative split point to have zero character logarithm. Thus a point with nonzero logarithm gives $E(1)\ne 0$.

Given a spectral chart $e$ and a lift $e(u)=E(1)$, linearity in one dimension gives $E=u_0 e$, and $u_0$ is nonzero under the preceding hypothesis. For a dual chart with relative image, `exists_eq_of_relativeSplitDual` supplies such a lift since the first-block line is relative. `exists_blockSwapSourcePacket_chart` applies `compactHeightWavePacket_rescale` to express the same packet in chart $e$ with shift $u_0\sigma$ and profile $y\mapsto f(u_0 y)$. The scale is independent of the shift, the profile and the point on the quotient.
