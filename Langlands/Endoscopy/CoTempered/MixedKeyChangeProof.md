# Proof of the scalar of a factor comparison for a key change

Module `Langlands.Endoscopy.CoTempered.MixedKeyChangeProof`.

It proves `KeyChangeScalarStatement` (module `MixedKeyChange`) as `keyChangeScalar`. The
source is AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3), Lemma 4.4.4
(1), scalar part, read for the key changes `MixedComparisonKeys.KeyChange` of the module
`MixedComparisonPair`, which are used in §7.6 case (c).

Write `Θ_b` for the twisted character `(D.L b).extendedTheta` at `b`. Three facts are
combined on a principal matching pair `(f, t)` at `b`:

- the terminal identity of the key change, `X.terminal f`: the cut distribution
  `X.Y.cuts f` is `β · Θ_b(f)`;
- the comparison field of the factor, `F₀.compare`: the transform
  `MixedPairing.transformed` of the packet of `a` under `F₀.dual` and `F₀.sign`, at `t`,
  is `F₀.beta` times the packet sum `B.S.connectedValue` at `b`;
- ECR1 at `b` (`D.ECR1 b`): `Θ_b(f)` is the packet sum at `t`.

## Forward direction

Assume the signed identity `MixedFactorSign.SignedIdentity` on `X.Y.cuts`. Take a
principal matching pair `(f, t)` at `b` with nonzero packet sum, given by
`MixedFactorSign.Nonvanishing`. The signed identity at `(f, t)` writes the cut
distribution as the transform of the packet of `a`. After substituting the equalities
`ea` and `eb`, rewriting the terminal identity with the signed identity, the comparison
field and ECR1 gives `F₀.beta · c = β · c` for the nonzero packet sum `c`, and
`mul_right_cancel₀` gives `F₀.beta = β`.

## Reverse direction

Assume `F₀.beta = β` and substitute `ea` and `eb`. For a principal matching pair `(f, t)`
at `b`, the cut distribution is `β · Θ_b(f)` by the terminal identity, then `β` times the
packet sum by ECR1, then `F₀.beta` times the packet sum by the hypothesis, and this is the
transform of the packet of `a` by the comparison field. The nonvanishing hypothesis is not
used in this direction.

The proof follows the arguments of `MixedFactorSign.beta_eq` and
`MixedFactorSign.signed_of_beta_eq`, with the terminal identity of the key change in place
of the identity supplied there by the GL transport.
