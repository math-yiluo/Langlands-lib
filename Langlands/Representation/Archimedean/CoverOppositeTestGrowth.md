# First-order growth of the lifted opposite-chart test

For a minimal parabolic pair, let \(c(Y)\) be the compact coordinate and
\(X(Y)\) the logarithmic split coordinate of the lifted opposite exponential,
defined by `coverOppositeSplitCoordinate`.
`contDiff_coverSplitCoordinate_opposite` writes \(X\) as the composite of the
opposite Lie algebra inclusion, the smooth base exponential, and the smooth
base logarithmic split coordinate. The lifted logarithmic coordinate vanishes
on the lifted maximal compact. Local Lipschitz continuity therefore gives
\(\|X(Y)\|\le B\|Y\|\) on a ball at zero in
`exists_norm_coverSplitCoordinate_opposite_le`.

Given a continuous compact section \(v\) with
\(\|v(c(Y))-v(1)\|\le D\|Y\|\) on a fixed ball,
`exists_coverOppositeTwistedSection_sub_le` bounds the difference of
\(\psi_\ell(Y)=\exp(\ell(X(Y)))v(c(Y))\) from \(v(1)\) by
\[
C(\|v\|_\infty+D)\|Y\|(1+\|Y\|)^m.
\]
The constants are uniform for \(\ell\) in a prescribed operator-norm ball.
On a smaller ball the proof uses the bound
\(|e^z-1|\le 2|z|\) for \(|z|\le 1\). Away from zero it uses the
polynomial bound from `CoverOppositeParameterGrowth` and the compact
supremum norm. `exists_coverOppositeMatrixTest_sub_le` specializes this
estimate to the conjugate shifted parameter of the modular coefficient.

The estimate supplies the test-difference hypothesis in
`CoverOppositeCoefficientEstimate`. It is derived for the contracting
split-translate argument in Bernstein–Krötz, [*Smooth Fréchet
globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684),
§12, which uses the opposite unipotent coordinates and split translates to
construct approximate Dirac sequences.
