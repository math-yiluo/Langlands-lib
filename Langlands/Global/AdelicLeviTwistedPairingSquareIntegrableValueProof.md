# The value of the convergent Levi integral at zero

`ArthurTruncation.leviTwistedTruncatedInnerProductSquareIntegrableValue`
proves that the weighted Levi integral of two square-integrable inducing
forms at zero equals their weighted induced inner product.

The proof takes the maximum of the thresholds for convergence near zero,
relative truncation decay and projection on the norm-one Levi fibres.

For every `R ⊆ Q` it first proves that the mixed integral

`∫_K ∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)} |β(y(m))| · δ_Q(m)^{−1} · |Λ^{T,R}φ(mk)| ·
τ_R^Q(H_0(m) − T) · |ψ(mk)| dm dk`

is finite (`leviPairingIntegrandAtZero` with the first function truncated
and the second not; `δ_Q(m)^{−1} = m^{−(ρ_Q + ρ̄_Q)}`). The compactly
supported weight `β` and the inverse modulus are part of this integral;
without them it diverges in general. For `R ⊊ Q`,
`integrable_relativeTruncation_mul_of_squareIntegrable_at_zero` applies
the strict exponent estimate to the truncated first form. The orbits of
`Λ^{T,R}φ` under `A_R` are interpolated with coefficients bounded by
`|a^{ρ_R}|` times a decaying exponential, because the normalized exponents
`μ` of `φ_R` (the ordinary exponents being `λ = μ + ρ_R`) have strictly
negative simple-root coefficients. The untruncated second form has the
local square-integrable chart bound `hasModerateChartBound_of_squareIntegrable`
(of `Langlands.Global.AdelicLeviSquareIntegrableChartBound`), with
majorant `|a^{ρ_R}|` in the relative split direction. The term at
`R = Q` uses `integrable_relativeTruncation_mul_of_squareIntegrable_self_at_zero`.

For an Iwasawa-compatible Levi measure,
`leviTwistedTruncatedInnerProduct_eq_inducedInnerProduct` (in
`Langlands.Global.AdelicLeviSquareIntegrablePairing`) then works on the
ambient rational parabolic quotients. The Iwasawa comparison at `Q`
transfers each mixed integrability to `R(F) \ G(𝔸)` and writes the
weighted inner product as an integral over `Q(F) \ G(𝔸)`. The relative
partition of the first form unfolds that integral into the sum over
`R ⊆ Q` of integrals over `R(F) \ G(𝔸)` (`integral_relative_partition`).
In each of these ambient terms,
`integral_weight_mul_relativeTruncation_conj_eq` (in
`Langlands.Global.AdelicLeviRelativeTruncationProjection`) averages the
untruncated factor over `U_R(F) \ U_R(𝔸)`, which replaces `ψ` by `ψ_R`.
It then applies the projection identity on the norm-one fibres
`M_R(F) \ M_R(𝔸)¹` (`exists_relativeTruncation_constantTerm_projectionPairing`),
replacing `ψ_R` by `Λ^{T,R}ψ`. The final Iwasawa comparison at `Q` and
Fubini's theorem express the resulting terms as the `R`-terms of the
weighted Levi integral at zero. The measure on an arbitrary Levi is a
Haar scalar multiple of a compatible one. Quotient measure and
integration carry that scalar through both expressions.

The proof formalizes the unfolding and projection argument in E. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, 2011, §5.2, printed p. 320. The partition is formula (8),
printed p. 317. The weighted induced product uses the Iwasawa convention
of §2, printed pp. 311–312.
