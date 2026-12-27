# The earlier comparison without finiteness at the selected labels

This module states `EarlierLocallyDiscreteStatement`. It is the form of the
earlier global comparison of
[`EarlierComparisonStatement`](EarlierComparison.md) that drops the hypothesis
`Inputs.selected`, finiteness of the discrete summands at each selected
auxiliary label. In exchange, the conclusion `Fibre.Discrete` is weakened to
[`Fibre.LocallyDiscrete`](LocallyDiscrete.md).

## Definitions

`PacketTable.Transfers.EarlierComparison.Comparison C` is a structure of
propositions about an earlier comparison `C : D.EarlierComparison x`. Its
seven fields are the fields of `EarlierComparison.Inputs` other than
`selected`, with the same statements and the same sources:

- `spectral`: spectral expansion of the discrete part on product tests,
  Arthur, *The Endoscopic Classification of Representations*, (4.1.1) and
  p. 418; Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, p. 239;
- `stable`: endoscopic decomposition with the stable multiplicity formula,
  Arthur (7.4.7) and Lemma 7.3.2, Mok (8.4.1)–(8.4.2), p. 238;
- `factor`: factorization of each stable linear form on product tests,
  Arthur (7.4.9)–(7.4.11), Mok (8.4.4)–(8.4.6);
- `proper`: vanishing of the proper Levi contribution, Arthur p. 418,
  Mok p. 239;
- `independent`: linear independence of the characters `C.trace` away from
  the distinguished place;
- `prescribed`: the auxiliary coefficients at the selected labels, Arthur
  pp. 421–422 between (7.4.12) and (7.4.13), Mok pp. 239–240;
- `matched`: the distinguished factor through the normalized transfer at the
  Arthur element (`Fibre.Matched`).

Every proof of `C.Inputs` gives one of `C.Comparison` by forgetting
`selected`.

## Statement

For every earlier comparison `C`, `C.Comparison` implies
`C.fibre.Earlier ∧ C.fibre.LocallyDiscrete`.

The fibre `C.fibre` has main coefficients `C.spectral.coefficient`: at a test
`f` and a label `l` away from the distinguished place, the sum of the weighted
characters `w_s θ_{π_s}(f)` over the summands `s` with label `l`, only finitely
many of which are nonzero. `LocallyDiscrete` asks exactly that the main
coefficient at each selected label `C.chosen ξ` be such a locally finite
nonnegative sum of characters of discrete terms. So this part of the
conclusion holds for every `C`, with or without `C.Comparison`.

## Use

The spectral normalization is that of $m$ times Arthur (7.4.8), where
$m$ is the global orbit count. In particular the weight of a grouped orbit
is $m$ times its modified multiplicity. In Mok (8.4.3) the orbit count is
one. Identifying the weights and proving automorphic occurrence of the
terms on the given globalization are separate requirements for the
application, as in [the earlier comparison](EarlierComparison.md).

Arthur takes the spectral sum in (7.4.16), printed p. 424, to be finite
and uses it to identify the provisional expression on the other side.
The Lean argument can run in the reverse direction. Given `ECR2` at the
same key, `LateComparisonStatement` takes `Earlier` to `Fibre.Extracted`,
including an aggregate identity with a finite character combination.
At positive degree, [`PositiveLocallyDiscreteStatement`](PositiveLocallyDiscrete.md)
then uses `Extracted` and `LocallyDiscrete` to deduce `Fibre.Discrete`.
This includes the index-two case of the identity subgroup. The statement
here supplies the two inputs `Earlier` and `LocallyDiscrete` on one fibre.
