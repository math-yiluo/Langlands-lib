# Absolute convergence of Levi pairings with unitary constant-term components

`Langlands.Global.weakConstantTermComponentPairingIntegrable` proves
`Langlands.Global.WeakConstantTermComponentPairingIntegrableStatement`. Fix a maximal
Iwasawa compact `K` as in the statement and a log-square-integrable automorphic form `Φ` for
`K`. Take a supplied automorphic exponent decomposition of the constant term of `Φ` along
a standard parabolic `P` with Levi `M`. For each unitary component in this decomposition,
the pairing with a square-integrable inducing form for the same `K` is absolutely
convergent at every point of the positive split component of `P`. The measure is the product
of Haar probability on `K` and quotient Haar measure on `M(F) \ M(𝔸)¹`.

The source is P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426
(2023), 109107, registered as `delorme-2023-spectral-theorem-langlands`. The exponent
decomposition is (3.2) on p. 10, the unitary sum is Definition 3.7 on p. 13, and the Levi
pairing is (3.7) in §3.4 on p. 15 of the published PDF (SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`).

## Proof

The proof applies `squareIntegrableInducedFormLeviSchwartz_of_siegelDecay` to
`squareIntegrableInducedFormSiegelDecay`. This gives the weighted `L²` estimate for the
inducing form `φ` on `K × M(F) \ M(𝔸)¹` with every nonnegative integer power of the Levi
quotient logarithmic height `σ`. Let `ψ` be the weak constant term of `Φ` along `P`.
The log-square-integrability of `Φ` allows `weakConstantTermLeviTempered` to be applied to
`ψ`. At each positive split point `x` it gives an exponent `n` for which
`ψ(x m k) / σ(m)^n` is in `L²` for the same measure.

`weakConstantTermComponentPairingIntegrable_of_leviEstimates` first uses Cauchy–Schwarz on
`φ(m k) σ(m)^n` and the conjugate of `ψ(x m k) / σ(m)^n`. The height is real and at least
`1`, so the powers cancel pointwise. Split-component equivariance of `φ` gives
`φ(x m k) = δ_P(x)^{1/2} φ(m k)`. Multiplying by the fixed half modulus at `x` therefore gives
integrability of the whole weak-term pairing at `x`.

For extraction, the unitary sum in the supplied decomposition witnesses the weak constant
term. Pairing integrability at every positive split point is stable under linear
combinations and split-component translations of the second entry. Indeed, translation
by `a` at `x` gives the pairing at `a x` multiplied by `δ_P(a)^{-1/2}`. The proof chooses
`a` so that the translation eigenvalue of the selected exponent, with the half-modulus
shift included, differs from those of the other unitary exponents. A Bézout polynomial in
that translation fixes the selected component and annihilates the others in the finite
sum, using powers of the corresponding generalized eigenvalue factors. Applying this
polynomial to the unitary sum gives the desired component and preserves integrability.
