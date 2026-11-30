# Proof of the convergent scalar cuspidal test expansion

`Langlands.Global.AdelicConvergentCuspidalTestExpansionProof` proves the scalar form of
Bernstein–Lapid (6.20) over number fields in every universe `u`.

```lean
theorem Langlands.Global.convergentCuspidalTestExpansion :
    Langlands.Global.ConvergentCuspidalTestExpansionStatement.{u}
```

Under the hypotheses of `ConvergentCuspidalTestExpansionStatement`, fix an inducing form and a
standard index `J`. For sufficiently regular source parameters `λ`, subtract the norm-one Levi
pairing of the selected twisted intertwiner's `J`-constant term from the corresponding pairing
of the Eisenstein series' `J`-constant term. The result is a finite sum of absolutely convergent
pairings with any cusp form on `M_J`. The selected contribution is zero when `J ⊈ Q`.
The competing terms may depend on `λ`, with fixed affine unnormalized exponent labels whose
ambient real linear parts are the actions of the corresponding Weyl elements.
See the [statement](AdelicConvergentCuspidalTestExpansionStatement.md) for the full hypotheses.

## Proof

The theorem applies `convergentCuspidalTestExpansionReduction` at universe `u`, with the
following proofs of its three premises.

- `constantTermAutomorphy` shows that the inducing constant terms along smaller standard
  parabolics are automorphic. [Module](AdelicConstantTermAutomorphyProof.md)
- `automorphicExponentDecomposition` gives a finite sum of automorphic functions with
  generalized unnormalized exponents for each of those inducing constant terms.
  [Module](AdelicAutomorphicExponentDecompositionProof.md)
- `leviCuspFormRapidDecay` gives the representative-wise bound used to prove integrability
  of the norm-one Levi pairing integrands. [Module](AdelicLeviCuspFormRapidDecayProof.md)

The reduction uses geometric unfolding to obtain the double-coset sum of (6.17), integrates
the proper-target terms against the cusp form to get zero, and identifies and cancels the
selected term. For the remaining full-target terms, it obtains the exponent labels from
the full inducing constant terms. Transporting these exponents through the intertwining
integral gives the fixed Weyl linear parts and offsets. The reduction proves integrability
of the pairing integrands before applying finite additivity. [Reduction](CuspidalTestExpansion/Reduction.md)

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), 187–234, §6.2, (6.8) on p. 202 for the pairing, and §6.10,
(6.17)–(6.18) on p. 208 and (6.20) on p. 209 for the comparison.
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
