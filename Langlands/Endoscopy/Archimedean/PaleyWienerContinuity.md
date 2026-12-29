# Automatic continuity from imaginary evaluations

Let $P$ be Paley–Wiener data in the sense of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.3, pp. 429–432. Let $V$ be a complex topological vector space with a compatible additive uniformity, and suppose $V$ is a Baire space. Consider a complex linear map $T$ from $V$ into `P.Space`. Membership of each value in that space is part of the hypothesis.

`PW.AutomaticContinuityStatement` says that the following are equivalent.

* For each index and each purely imaginary parameter, evaluation of $T$ there is continuous on $V$.
* The map $T$ is continuous for the inductive limit topology and factors continuously and linearly through `P.Stage r` for some single positive radius $r$.

In particular the common radius is for the whole of $V$, even though membership in `P.Space` only supplies a radius for each individual vector. No countability hypothesis on the index set is used.

This is a derived continuity criterion motivated by the forward map in IV.1.4, p. 433. It can be used separately on Baire spaces of tests of fixed support. The idea is to recover evaluations off the imaginary axis by taking limits of linear functionals on complex lines. The preimages of the stages then have the Baire property, since their growth conditions involve countably many degrees and arbitrary intersections of closed inequalities. A countable cover by these linear subspaces forces one of them to be all of $V$. On this stage the defining seminorms pull back to lower semicontinuous seminorms and hence to continuous ones by barrelledness.
