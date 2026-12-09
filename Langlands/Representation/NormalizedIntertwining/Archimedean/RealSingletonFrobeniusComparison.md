# Frobenius comparison for a convergent real singleton swap

For \(\operatorname{Re}(u)>0\) and \(\varepsilon\in\{0,1\}\), the scalar
`realCharacterSwapScalar μ ε u` is the lowest-mode angle integral
multiplied by the Haar measure ratio for \(\mu\) relative to Lebesgue
measure. The angle integral gives the phase `i^ε` and the real Gamma
quotient at `u+ε`.

`real_adjacentIntegral_value_eq_blockFrobMap_on_compact` assumes that
every compact-finite block vector \(v\) has determinant-character
covariance \(v(g)=\chi_a(\det g)v(1)\) for the chosen character at
position \(a\). For adjacent positions \(i,j\), the parameter
\(u=s_i-s_j+e_i-e_j\) includes the added twist and satisfies
\(\operatorname{Re}(u)>0\). The theorem takes Frobenius data with
multiplier `genericMultiplier u ε` for \(\varepsilon\in\{0,1\}\) and an
`IsIntertwiningIntegral` witness for the swap with measure \(\mu\).
Given a common compact-finite input in the real standard module and in
the singleton block induction, the signed chart formula and cotangent
substitution express the compact evaluation of the supplied integral
as an angle transform. The Frobenius comparison for that transform
identifies this value with the generic Frobenius map on the same input
multiplied by `realCharacterSwapScalar μ ε u`.
