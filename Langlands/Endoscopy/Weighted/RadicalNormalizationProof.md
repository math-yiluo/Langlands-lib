# The radical normalization

`radicalNormalization` proves
[`RadicalNormalizationStatement`](RadicalNormalization.md): the opposite
determinant identities `OppositeDeterminantStatement` and the normalized
integral formula `RadicalIntegralStatement` for the substitution after (6.2)
in Arthur, *The local behaviour of weighted orbital integrals*, pp. 251–252.

The proof is one line and has two inputs:

- `radicalNormalization_of_radicalChange` in
  [`RadicalNormalizationReduction`](RadicalNormalizationReduction.md). It
  proves the determinant identities outright and derives the integral formula
  from [`RadicalChangeStatement`](RadicalChange.md).
- `radicalChangeStatement` in [`RadicalChangeProof`](RadicalChangeProof.md).
  It proves `RadicalChangeStatement` in universe `t`: for a Levi point $z$
  with $\det A\ne0$, where $A=1-\operatorname{Ad}(z)^{-1}$ on the radical,
  the change of variable `radicalChange χ z` on the rational radical is
  bijective and maps every Haar measure $du$ to $|\det A|^{-1}\,du$, with
  $|\cdot|$ the residue-normalized absolute value.

Applying the first to the second gives the statement for all universe levels
`t v w l`.
