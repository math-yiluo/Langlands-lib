# Real character lists as singleton block inductions

`realCharacterBlocks` puts the smooth determinant-character blocks of a
real character list into the shape whose blocks all have size one.
`realCharacterBlocks_inducedKFinite_zero` identifies the compact-finite
function space of that induction at zero additional twist with the
\(\mathrm{O}(n)\)-finite functions in the real standard module for the
same ordered list.
Both scalar models have the same position characters and the same
normalized principal-series covariance.

For adjacent positions \(j=i+1\), let \(u=e_i-e_j\) be the character
exponent difference and assume \(\operatorname{Re}(u)>0\).
`realCharacterBlocks_adjacentIntegral_value_eq_blockFrobMap` takes an
additive Haar measure \(\mu\), a parity parameter \(\varepsilon\in\{0,1\}\),
Frobenius data for the source and swapped lists with multiplier
`genericMultiplier u ε`, and an `IsIntertwiningIntegral` witness for the
unnormalized swap at zero additional twist. On each compact-finite input,
the integral image equals the Frobenius image scaled by
`realCharacterSwapScalar μ ε u`, as functions on \(\mathrm{GL}_n(\mathbb R)\).
The compact Frobenius comparison gives equality on the compact subgroup.
Both images have the same permuted principal-series character, so the
Iwasawa decomposition extends the equality to the group.
