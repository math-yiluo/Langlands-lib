# Sigma-lifts and irreducible normalized parabolic induction

`Langlands.BaseChange.sigmaLiftInduction` proves
`SigmaLiftInductionStatement.{u, v, uV, uW}`. The two irreducible normalized
product inductions are admissible, and the induced σ-intertwiner realizes
the lift with constant `∏ i, c i`.

## Proof

The theorem applies `sigmaLiftInduction_of_twistedFormula` with two instances
each of the σ-lift character identity and the twisted induced character
formula.

- `sigmaLiftCharacterIdentity.{u, v, uV, uW}` turns the σ-lift of each factor
  into a Shintani character identity at associated regular points.
  `sigmaLiftCharacterIdentity.{u, v, max u uV, max v uW}` gives the reverse
  implication for the induced representations. Their carriers use the maxima
  of the respective field and factor-carrier universes.
- `twistedInducedCharacterFormula.{u, u, uV}` gives the ordinary induced
  character formula by taking `E = F`, `σ = 1`, `l = 1`, and the identity
  intertwiners in `inducedCharacterFormula_of_twisted`.
  `twistedInducedCharacterFormula.{u, v, uW}` gives the formula over `E`
  with the induced σ-intertwiner.

The reduction uses `sharedInducedCharacterExpansion_of_formulas` to express
the two induced character values at an associated regular pair as finite
sums with the same relative discriminant weights and associated block
arguments. In each summand the twisted block values are the ordinary block
values multiplied by the respective `c i`. Factoring `∏ i, c i` out of the
sum gives the induced Shintani identity, and the factor lift hypotheses
give `∏ i, c i ≠ 0`. The reduction applies the reverse character identity
with `inducedSigmaIntertwiner σ B A` and the admissibility proofs from
`isAdmissible_normalizedProductInduced`.

## Source

Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mémoires de la SMF 124 (2011), II.4.4, Lemme
(printed p. 85), derives induction compatibility from the character formulas
in II.4.5 (printed pp. 86–88). The proof uses the σ-lift character identity
of II.2.9 (printed p. 69) and the ordinary specialization following
formula (3) on printed p. 88.

- Literature ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
- SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- PDF pp. 77 and 93–96.
