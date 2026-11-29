# Finite unitary components of a weak constant term

`weakConstantTermUnitaryComponents` proves
`WeakConstantTermUnitaryComponentsStatement`. It lists the unitary
components of a supplied weak constant term by a finite set of distinct
real frequencies. The components retain their automorphic and generalized
exponent properties. With `WeakConstantTermComponentPairingIntegrableStatement`,
the pairing of each listed component with every square-integrable inducing
form is absolutely convergent on each positive Levi slice.

The proof filters the exponent set of the defining decomposition by
vanishing real part. The real and imaginary projections on the scalar
factor of the character tensor product write each selected parameter as
`imaginaryParameter` of a real frequency. Equality of two such frequencies
implies equality of the corresponding complex exponents, so the listing is
injective in the frequencies. Reindexing the finite sum preserves the weak
constant term, and the component integrability premise applies to each
entry of the reindexing.

The construction expresses Delorme's decomposition (3.2) and Definition
3.7 in real frequency coordinates. The pairing integrability input is the
component version of (3.7). See Patrick Delorme, *On the spectral theorem
of Langlands*, Advances in Mathematics 426 (2023), 109107, §3. The PDF in
`delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
