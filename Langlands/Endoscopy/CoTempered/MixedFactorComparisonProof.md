# Proof of the factor comparison of AGIKMS Lemma 4.4.4 (1) for two ordered sides

Module `Langlands.Endoscopy.CoTempered.MixedFactorComparisonProof`.

This module proves `MixedFactorComparisonStatement` (module `MixedFactorComparison`) as the
theorem `mixedFactorComparison`. The statement is the chain of equalities in the proof of
Lemma 4.4.4 (1) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, divided by
the index `(G : G°)` and read on one connected test: for two ordered sides `source` (a key
presenting `ψ`) and `target` (a key presenting `ψ̂`) with the same factor group, the
signed transform of the source packet under the duality `dual` and the signs of `J` is
`β` times the stable distribution of the target packet.

## Declarations

- `mixedFactorComparison : MixedFactorComparisonStatement`.
- The private lemma `MixedFactorComparison.factor_eq`: for a key `k` presenting a factor
  parameter `P` (`B.P k = P`), a packet `L` over `P` equal to `B.packet k` up to this
  identification, a parameter `Q` with the same group, a duality `dual` and signs `sign`
  equal to those of `J`, and virtual characters at `k` on the identity component equal to
  `J.sign π · θ(J.dual π)` on connected tests, the value of `J.realize (B.P k) 0` on the
  normalized packet sum of `k` at its Arthur element (`0 + sψ`), at a connected test `f'`,
  is `MixedPairing.transformed L dual sign f` for every connected test `f` of `Q` equal to
  `f'` up to the group identification. It unfolds `MixedPairing.transformed`,
  `ECR.Spectrum.weightedValue`, `MixedPairing.image` and
  `PacketTable.Duality.realize_virtualPacket` into sums over the occurrences of the packet
  and compares them term by term, with `ECR.Spectrum.realize_single`, the virtual character
  hypothesis, and `ECR.Spectrum.theta_heq` with `ECR.Spectrum.connected_val_heq` for the
  change of group.

## Proof

Fix a connected test `t` of the target factor group, and let `t₀` be its cast to the
source factor group along the group equality `hg`.

1. **Matching at the source key.** The surjectivity hypothesis gives a twisted GL test `f`
   matching `source.atKey rfl t₀` at `source.key` for the principal embedding.
2. **Key change.** The key-change hypothesis applied to this matching pair gives a twisted
   GL test `f'` matching `target.atKey rfl t` at `target.key`, with
   `T f = β · Θ̃_{target.key}(f')`.
3. **Aubert duality and principal transfer.** Apply
   `D.PrincipalAubert source.key J (D.L source.key).extendedTheta T` to the normalized
   packet sum `v` of `source.key` at its Arthur element. Its premise, that the twisted
   character of `source.key` at every principal matching pair `(f, t)` is the realization of
   `v` at `t`, is ECR1 at `source.key` after `ECR.Spectrum.realize_virtualPacket_add`
   identifies that realization with the connected value. Hence
   `T f = J.realize (B.P source.key) 0 v (source.atKey rfl t₀)`.
4. **The source side.** By `factor_eq`, applied with the side equation `source.eq`, the
   group equality `hg`, the hypothesis that `dual` is `J.dual`, the signs of `J` and the
   virtual character hypothesis at `source.key`, the last value is
   `MixedPairing.transformed (source.eq ▸ B.packet source.key) dual (J.sign) t`; the test
   `source.atKey rfl t₀` is `t` up to the two casts.
5. **The target side.** ECR1 at `target.key` turns `Θ̃_{target.key}(f')` into the connected
   value of `B.packet target.key` at `target.atKey rfl t`, which is the connected value of
   `target.eq ▸ B.packet target.key` at `t` by `ECR.Spectrum.connectedValue_heq`.

The chain `transformed … t = T f = β · Θ̃_{target.key}(f') = β · connectedValue … t` is the
conclusion.
