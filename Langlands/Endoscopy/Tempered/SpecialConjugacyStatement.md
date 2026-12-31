# Special orthogonal conjugacy and the paired sum

`Langlands.Endoscopy.Tempered.SpecialConjugacyStatement` isolates the
determinant condition when identifying the orthogonal matrix fibers in
the regular coefficient comparison of Atobe–Gan–Ichino–Kaletha–Mínguez–
Shin, *Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, arXiv:2410.13504v3, Appendix D.4, pp. 188–189. This auxiliary
result combines isometric conjugacy with the transformation law of the
Pfaffian and the reflection in a nonsingular line.

Over an algebraically closed field of characteristic zero let $J$ be
invertible and symmetric on a finite index set $I$. Suppose $A$ and $B$
are skew-adjoint with respect to $J$ and there is an invertible $U$
with $UA=BU$. Assume one of the following conditions.

* The cardinality of $I$ is odd.
* For some $m\ge 0$ there is a bijection $e$ from
  $\operatorname{Option}(\mathrm{Fin}(m))\times\mathrm{Bool}$ to $I$
  such that the full signed paired sums $P_e(JA)$ and $P_e(JB)$ agree.
  In this case also assume that if $A$ is singular then it is semisimple.

Then there exists $Q$ with $\det Q=1$, $Q^tJQ=J$ and $QA=BQ$.
The sum $P_e$ is `pfaffianSum`, with all pair orders and orientations.
