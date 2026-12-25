# Proof of the comparison data of AGIKMS Lemma 4.4.4

Module `Langlands.Endoscopy.CoTempered.MixedComparisonProof`.

The theorem `Langlands.Endoscopy.CoTempered.mixedComparison` proves
[`MixedComparisonStatement`](MixedComparison.md). The statement is the first displayed
chain in the proof of Lemma 4.4.4 (2) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, printed pp. 89–91, evaluated on matching pairs, together with the
twist comparison for a full even orthogonal group. Its conclusion is the twist comparison
and the commutation clause `MixedComparison.Commutes` for the duality `dual`, the signs
`J.sign` and the factor comparisons `pos`, `neg`. Of the factor comparisons only their
dualities and signs, which the hypotheses identify with those of `J`, and the values
`MixedPairing.transformed` of the factor packets enter the proof.

## Declarations

- `mixedComparison : MixedComparisonStatement`.
- Two private lemmas used in the proof:
  - `MixedComparison.factor_eq`: for a key `k` presenting a factor parameter `P`
    (`B.P k = P`), a packet `L` over `P` equal to `B.packet k` up to this identification,
    a duality `dual` and signs `sign` equal to those of `J`, and virtual characters at `k`
    on the identity component equal to `J.sign π · θ(J.dual π)` on connected tests, the
    value of `J.realize (B.P k) 0` on the normalized packet sum of `k` at its Arthur
    element, at a connected test `f'`, is `MixedPairing.transformed L dual sign f` for every
    connected test `f` of the factor group equal to `f'` up to the group identification.
  - `MixedComparison.left_eq`: at the key `y`, if the virtual characters of `y` at `s` on
    the transported test `hg ▸ f` are `J.sign π · θ(J.dual π)`, then the normalized
    signed weighted value of the packet of `y` at `s + sψ` on a test `f` at `x` is
    `J.realize (B.P y) s` of the normalized packet sum of `y` at `s + sψ`, evaluated on
    `hg ▸ f`.

Both lemmas rewrite the `J.realize` side with `PacketTable.Duality.realize_virtualPacket`
into a normalized sum over the occurrences of the packet, unfold
`ECR.Spectrum.weightedValue` and `MixedPairing.image` on the other side (`factor_eq` also
unfolds `MixedPairing.transformed`), substitute the virtual character hypothesis, and
compare the two sums term by term with `ECR.Spectrum.realize_single` and
`ECR.Spectrum.theta_heq` for the change of group. In `factor_eq` the connected tests are
compared through their underlying tests with `ECR.Spectrum.connected_val_heq`.

## Proof

1. **Twist comparison.** For a full even orthogonal group at `x`, the hypothesis supplies
   the component tests, the determinant twists `t`, `t'` and their packet actions. The
   field `commutes` asks for
   `image dual (J.sign) (t.twist π) = (image dual (J.sign) π).mapDomain t'.twist`; both
   sides are `Finsupp.single (t'.twist (dual π)) (J.sign π)` by
   `Finsupp.mapDomain_single`, the equivariance `dual (t.twist π) = t'.twist (dual π)` and
   the invariance of the signs.
2. **Decomposition.** For `s` and a test `f` supported at `(x, move s)`, the
   decomposition hypothesis gives `n`, tests `t j` and pure matching pairs `h j` with
   `θ_π(f) = ∑ⱼ θ_π(t j)` for every irreducible `π`, each `t j` supported at
   `(x, move s)` and matching `h j`. These are the data of the commutation clause.
3. **Linearity.** Writing the weighted value as the sum over the occurrences `i` of the
   packet of `y` of `pairing i · J.sign(π_i) · θ_{dual π_i}`, the decomposition of `f`
   and an exchange of the two finite sums show that the normalized weighted value at `f`
   is the sum over `j` of the normalized weighted values at `t j`.
4. **One summand.** Fix `j`. The transport hypothesis gives that `hg ▸ t j` is supported
   at `(y, s)` and matched by a pair `h'` whose components are those of `h j` up to the
   group identifications. By `left_eq` and the virtual character hypothesis at `y`, the
   normalized weighted value at `t j` is `J.realize (B.P y) s v (hg ▸ t j)`, where `v` is
   the normalized packet sum of `y` at `s + sψ`.
5. **Transfer.** Apply `D.EndoscopicAubert y J s` to `v` and to the normalized packet sums
   `vp`, `vn` of the positive and negative keys of `D.choice y s` at their Arthur elements
   (`0 + sψ`). Its premise is checked on every supported test and matching pair:
   `ECR.Spectrum.realize_virtualPacket_add` turns the three realizations into the
   distributions at `s` and at `0`, and ECR2 at `y` (`D.ECR2 y`) identifies the
   distribution of `y` at `s` with `ECR.Endoscopic.value`, the product of the connected
   values of the factor packets; these are the connected values of the packets of the two
   keys by `ECR.Spectrum.connectedValue_heq`, since the factor packets of `D.E y s` are the
   packets of the keys transported along `(D.choice y s).pos.eq` and
   `(D.choice y s).neg.eq`. The conclusion is that `J.realize (B.P y) s v (hg ▸ t j)` is
   the product of `J.realize` at the two keys, at the identity component, on the connected
   tests of `h'`.
6. **Factors.** Each of the two factors is the corresponding `MixedPairing.transformed`
   value at `(h j).1`, respectively `(h j).2`, by `factor_eq`, applied with the factor group
   equalities, the hypotheses that `(pos s).dual`, `(neg s).dual` are `J.dual` and
   `(pos s).sign`, `(neg s).sign` are `J.sign`, and the virtual character hypotheses on
   connected tests at the two keys.

Summing over `j` gives the value identity of the commutation clause.
