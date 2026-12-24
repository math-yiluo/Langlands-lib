# A dense set of proportionality equations

Mœglin–Waldspurger, vol. 2, X.7.7, p. 1237, reduce the first key hypothesis
of X.3.5 to points arising by localization. The conclusion of the global
calculation on p. 1239, equation (3), is an implication between two linear
forms. This module gives a sufficient local criterion to pass from that
implication on a dense set to a smooth scalar on the nonarchimedean target.

Fix the comparison, parameter map $q$ and exceptional set $X$ of
`PadicKey`. At a strongly regular auxiliary row $p$ let
$$
 D_p(f) = f_L^{M'}(p), \qquad N_p(f) = \epsilon_L^{M'}(f)(p).
$$
Both forms have domain `Epsilon.tests00`. `constantRow` takes the Levi
constant term then the compact auxiliary sum. `epsilonRow` evaluates the
almost compact epsilon class. Both use the same transfer factor and the
neutral orbital integral divided by the centralizer index, as in X.3.5 (1),
p. 1164. `kernelLocus` consists of rows where $\ker D_p\subseteq\ker N_p$.
The input `DescentLaws` is the local descent and determination package of
simultaneous transfer in Endoscopy.

`RowTopology` asserts that the kernel locus is closed for each weighted
datum with matching transfer, and the projection from rows to their
image in the downstairs target is open. The topology on each space is
induced by the rational points. In particular dense verification of (3)
implies it everywhere, even before addressing local constancy.

For `DenseCriterion` the extra hypothesis `LocalCondition` makes explicit
what is needed near points at which division by the constant term fails.
At each point either some allowed test gives $D_p(f)\ne0$, or throughout
a neighborhood the forms $N_r$ are zero on all allowed tests. A neighborhood
without rational matches satisfies the second condition. Under this
hypothesis `KeyOne` is equivalent to density of the kernel locus in each
elliptic row space. There is then a unique locally constant multiplier
normalized by zero at every point with $D_p=0$. Its values agree on lifts
related by a central translation followed by geometric conjugacy.

The criterion concerns the passage from (3) to the multiplier. The
construction of global tests proving (3) at the localizations, their
density and the verification of the local condition are separate inputs
to its application.
