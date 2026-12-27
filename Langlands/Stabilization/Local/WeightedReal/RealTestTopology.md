# The topology on real test functions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, pp. 468–469, give \(C_c^\infty\) its usual
topology before forming the product over height cutoffs. On p. 470
they fix a compact support \(K\) and use finite sums of seminorms
\(\sup_{x\in K}|Df(x)|\) for left invariant differential operators
\(D\). On p. 473 they pass from continuity for each \(K\) to continuity
on \(C_c^\infty\).

`RealTestTopologyStatement` compares the two implementations of this
topology on a Hausdorff second countable real Lie group \(G\) modeled
on a finite-dimensional real normed space \(E\). This applies in a
rational trivialization of a real twisted space. Tests are complex
valued, with no choice of a Haar measure.

* `testTopology E G` is final among locally convex real vector
  topologies for extension by zero of smooth compactly supported
  functions from the open coordinate charts.
* For \(S=\texttt{ArchTest.source}\) on \(G\), `S.topology` uses the
  inclusions from the spaces `S.stage K`. Their topology is induced by
  restriction to compact sets of all words in Lie derivatives, including
  the empty word. For a function supported in \(K\), all these derivatives
  are supported in \(K\) by `ArchTest.word_support`.

The statement asserts equality of the two topologies on the same space
of tests. It also identifies `testsOn E K` from `PaleyWienerLift` with
`S.stage K` for every compact \(K\) and states that `S.stageTopology K`
is the subspace topology from `testTopology E G`. These comparisons are
derived to relate the continuity used for the height cutoffs to the one
used in the real orbital quotient of `ArchIntegrals.invariant`.
