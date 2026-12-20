# Transfer at the common elliptic indices of twisted descent

`InducedTransferStatement` supplies the nonstandard Lie input to
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3,
pp. 171–173. Use the correction in §1 of the errata of 3 November 2009,
p. 1. At each common index $x=(s',\bar L)$ the ratio in (21) is

$$ c_I(x)/c_J(x)=[S_1:S_2]^{-1}=c_x. $$

The first stable value is the epsilon term, the second the barred term.
The equation required on p. 173 multiplies the barred value by $c_x$.

Take the elliptic diagram and center geometry of `InducedPairs`, with
`LeviCentralizerSpaces`, and induced pairs $I_x$ in characteristic zero.
Use compatible label fields over a common finite field $k$ for a source
local field and this destination. For the given finite family require

$$\operatorname{char}k >
  \sup_x \mathrm{pairedPrimeBound}(\psi_x).$$

This is a bound for the displayed family. It does not bound which
families can arise in descent. At each index assume paired Lie evaluations
over both fields, both ordinary comparisons, geometric support at the
destination and the integral identity at the source.

The first conclusion identifies the destination correspondence with the
one in $I_x$ and gives the full regular equation at every index. The
second uses `InducedPairsStatement` as a separate input. If the terms of
the two expansions are the indicated evaluations at the two projected
parameters, the parameters correspond and the corrected ratio holds for
a realizing family of fixed center diagrams. The weighted terms agree
index by index and the barred and epsilon sums agree.

This is the application of `PairedTransferStatement` to the hypotheses
of `InducedPairsStatement`. It assumes the geometric descent data and
the individual comparisons and does not assert the full twisted lemma.
