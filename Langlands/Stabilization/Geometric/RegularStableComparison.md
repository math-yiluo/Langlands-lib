# Detecting a common ratio in a stable orbital sum

In the stable product formulas of Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.12)–(3.12′), a common factor for one regular stable class can be separated from the individual orbital summands. This module derives a criterion for that separation using the basis convention of `OrbitalNormalizations`.

Fix a distribution basis $B$, a strongly regular stable class $\delta$, and a system $L$ of coherent lifts with quotient measures. `RegularKernelAt` requires the measured sum $\sum_c L_c(f)$ to vanish whenever the single basis sum $\sum_c B_c(f)$ vanishes, with $c$ running over the rational orbits modulo the central torus in $\delta$. The test is made on the full test space for each fixed $\delta$. Testing only functions annihilated by every stable sum would impose a weaker condition.

Assume each $B_c$ has an orbital integral realization with a nonzero ratio. Then `regularKernelAt_iff` proves that the condition is equivalent to a common $a\in\mathbb C^\times$ such that every measured integral has ratio $a$ to its $B_c$. In particular it includes integrability at the chosen lifts.

* Strong regularity gives semisimplicity, with unipotent factor the identity. Thus the semisimple class of each orbital label contains the representative itself. Points with equal central offsets are geometrically conjugate, so all the labels belong to the same part of the distribution basis. Injectivity of the orbital indexing map and independence in that part prove `regular_independent`.
* Transport and uniqueness of the individual ratios give $L_c=r_c B_c$. The unweighted sum $S$ of the $B_c$ is nonzero by independence. Choose $y$ with $S(y)\ne0$ and apply the kernel condition to $x-S(x)y/S(y)$. The weighted sum is a scalar multiple of $S$, and linear independence forces every $r_c$ to equal that scalar. The converse follows by factoring the common scalar out of the sum.
* `RegularKernelAt.transfer` applies the change of offset formula to show that the criterion is independent of the lifts normalized by one Haar family. The change is common to all the orbits.

This result gives an equivalence. It does not impose a relation between an arbitrary family of centralizer volumes and an independently chosen basis.
