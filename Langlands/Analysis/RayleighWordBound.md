# Operator words on a sum of squares eigenvector

Fix a parameter of a `Langlands.Analysis.RayleighSystem` and write $T_i$
for the $d$ operators, $Q=\sum_iT_i^2$ for `laplace`, and $p(u)=\|Ju\|$
for a seminorm given by a linear map to a normed space. Two estimates
enter `BracketBound.norm_word_le`.

* `BracketBound` requires $p(t[T_i,T_j]u)\le\delta M$ whenever
  $p(tT_ku)\le M$ for all $k$, for every word $t$ and vector $u$.
* `EnergyBound` requires $p(T_i u)^2\le p(u)(p(Qu)+M)$ when all
  $p(T_j u)\le M$. For the given ambient map, `energyBound_incl` follows
  from symmetry and Cauchy–Schwarz, since the sum of the squares is the
  pairing of $u$ with $Qu$.

Suppose $Qv=bv$, $|b|\le2$, and $\delta\le1$. Then
$p(wv)\le C_m p(v)$ for every word of length at most $m$. The factor
`wordFactor` starts at $C_0=1$ and satisfies $C_{m+1}=(2dm+3)C_m$.

The proof uses the commutator product rule. Moving a letter across $w$
introduces one bracket per letter, even with an arbitrary prefix. Applying
this twice per summand of $Q$ gives
$p([Q,w]v)\le 2d|w|\delta M$ when all products through length $|w|+1$
are bounded by $M$ on $v$.

For the induction step take $M$ to be the maximum through length $m+1$ and
$K=C_m p(v)$. If a nonempty word $T_i w$ attains the maximum, then
$p(Qwv)\le (2dm+2)M$ by the commutator estimate and the eigenvector
equation. Applying the energy inequality to $wv$ gives
$M^2\le K(2dm+3)M$. This proves the claimed bound, with zero maximum and
an empty maximizing word handled separately.
