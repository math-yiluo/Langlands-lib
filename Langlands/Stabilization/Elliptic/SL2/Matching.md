# Kottwitz matching and the two Labesse–Langlands characters

For $G=\mathrm{SL}_2$ over a number field $F$, choose any [trace
index](TraceIndex.md) `I`. Use the explicit input
[`GlobalTorusTateNakayamaStatement`](../AdelicTorusDuality.md).

`MatchingStatement` asserts that one can choose a [strong
representative](StrongIndex.md) $r_t$ in every geometric class
$b_t$ of nonsplit trace. For every such choice, `splitDatum`
takes the identity inner twisting and the full group as its own
derived subgroup. It is regular elliptic, and $\mathfrak K_t$ has a
unique nonidentity element $\kappa_t$. There is a unique family of
characters $\chi_{t,a}$ satisfying
[`RegularDatum.HasObstruction`](../GlobalObstruction.md) for every
adelic class $a$ above $b_t$. The equality $r_t^{\rm st}=b_t$
identifies the two fibres used to evaluate the obstruction.

For every quadratic field $E$ in the index and every regular
norm-one point $z$ of trace $t$, the statement requires
$$
\chi_{t,a}(\kappa_t)=\epsilon_{E/F}([\det g_a]),
\qquad g_a\,\mathrm{embed}(z)\,g_a^{-1}\in a.
$$
This applies even if the rational class chosen at $t$ differs from
that of $z$. The order-two calculation in [the obstruction
comparison](Obstruction.md) only needs the common locus of
rationally represented adelic classes. Changing the rational
representative preserves that locus.

In the notation of [the orbital identity](Orbital.md),
`MatchesByObstruction` gives the two cases of Kottwitz (9.3.1),
with the identity datum indexed by the trivial element and the
quadratic tori by the nontrivial element as in Labesse–Langlands,
p. 756. For the latter choice see also the [matrix
comparison](Comparison.md). The equations are
$$
S_t(f_0)=\sum_a\chi_{t,a}(1)\,O_a(f),\qquad
h_E(z)=\sum_a\chi_{t,a}(\kappa_t)\,O_a(f).
$$
`MatchingStatement` makes these equations equivalent to
$S_t(f_0)=S_t(f)$ together with `OrbitalData.MatchesTori`, for
arbitrary functions. The equivalence compares weights term by term.
Convergence of the orbital sums is a separate issue, and transfer is
specified only by the matching equations.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.8), the character average and the signed
  orbital sum preceding (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§6.1–6.6, pp. 381–383, and §§9.2–9.3, pp. 392–393, (9.3.1).
