# Finite-place implications of the two isolation arguments

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed pp. 1238–1240, first isolate the kernel
implication (3) from (2), then cancel the sum of stable unit products
after (1) on p. 1240. This module combines those steps in the
finite-place setting of `FiniteEpsilon.Family`. The multipliers use
the auxiliary normalization of X.3.5, pp. 1164–1165.

## The first isolation

At each finite place of the level, `Coverage` requires the local
alternative of `PadicKey.LocalCondition` and density, for each
elliptic datum, of the following rows. Either the rational norm
fibre is empty, or every allowed input admits an expansion with the
conditions of `SeparatingTests.Isolates`. These include vanishing
on the specified tests and a pair of separating places for each
competitor. The tests obey the exceptional restrictions, with regular
support and two relative cuspidality places as in X.7.2, p. 1228.

Under the stated interpolation, projection, transfer and density
laws the first conclusion is a unique normalized system of
locally constant finite multipliers satisfying key hypothesis 1.
The normalization sets a multiplier to zero where the corresponding
transferred constant term vanishes on the entire allowed domain.

## The second isolation

`Selection` specifies local conditions before any finite test is
chosen for this step. Every excluded term has a prescribed zero at
one finite place. On the selected classes `Change` records the actual
scalar \(a_i\) of the inverse central character or of the normalized
transition at \(i\). At each infinite place \(v\) the two orbital
values are transported by the same scalar \(b_v\). Require
\(\prod_i a_i\prod_v b_v=1\). The chosen infinite ordinary factors
are nonzero. The outside volumes are normalized almost everywhere
and the weights are nonnegative on the selected classes. The chosen
class is integral outside the level and has positive weight.

With the additional covariance, stable volume and cancellation laws
in the statement there exists a test family realizing the isolation.
If the expansion vanishes on every family with the prescribed values,
then for every system of finite multipliers satisfying key hypothesis 1,
\[
 \sum_{i\in V_{\mathrm{fin}}}\epsilon_i(M',\delta_i)
   +\sum_{v\mid\infty}
       \frac{SI(\delta_v,h_v)}{SI(\delta_v,g_v)}=0.
\]
The ratios use the convergent stable rows in `KeySum.Infinite`,
with the common discriminant omitted. Identification of these
ratios with archimedean multipliers, construction of global data
giving coverage and selection, and the trace identities providing
vanishing remain separate inputs to the full argument.
