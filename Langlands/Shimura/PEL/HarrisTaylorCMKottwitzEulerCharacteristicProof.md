# Euler–Poincaré integrality on the Harris CM tower

The theorem `cmHarrisKottwitzEulerCharacteristic` proves
`CMHarrisKottwitzEulerCharacteristicStatement` at universes `wS` and `wR`.
For each finite part satisfying the stated hypotheses, a single integer
times the rank `n` gives the alternating sum of the Hecke multiplicity
dimensions at every coefficient place.

The proof splits the rank `n` into zero and successor. The zero case contradicts
`D.rank_gt_one`. At a successor rank it applies
`cmHarrisKottwitzEulerCharacteristic_of_statements` with the complex
uniformization, the λ-adic–Betti comparison, the Betti tower Matsushima
formula, and the automorphic Euler–Poincaré integrality theorem. The
complex uniformization is `cmHarrisComplexUniformization`. The comparison
`cmHarrisLambdaBettiNaturality` is natural for all small-level transporters
after forgetting the Galois action. Applying
`cmHarrisBettiTowerMatsushimaStatement_of_level` to
`cmHarrisBettiLevelMatsushima` gives the tower formula.
The final input is `cmHarrisAutomorphicKottwitzEulerCharacteristic`.

The reduction uses the Betti tower with coefficients in `K` to compare
the Hecke multiplicity dimensions after extension of scalars to `K_λ`
and to `ℂ`. Matsushima's formula identifies the complex dimension with
the corresponding automorphic dimension multiplied by the number of
copies in the complex uniformization. Write `I` for the finite set indexing
these copies. Thus if the automorphic
alternating sum is `n · a`, the tower alternating sum is
`n · ((Nat.card I : ℤ) · a)`, with the same witness for every `ℓ` and `λ`.
