# A local Levi test for a quotient integral

`LeviSlicesLaws` is a step toward the local test formula of Mœglin–Waldspurger, volume 1, II.1.7(4), p. 199, for the equisingular integrals of II.1.2, pp. 185–186. Write $\pi:G(F)\to M(F)\backslash G(F)$ for the left quotient map in the chosen Levi coordinates.

Fix an equisingular point $p$ with a perturbation chart and ambient centralizer model. For a compact test $f$, the map $g\mapsto R_g f$ of `LeviSlices` is locally constant. Using `TraceFormula.Local.EquisingularSupportStatement`, one obtains a compact $K\subset G(F)$ on which these tests take finitely many values. For all $y$ sufficiently close to $p$, whenever $\pi(g)\notin\pi(K)$, the test $R_g f$ vanishes on the entire rational twisted orbit of $y$.

Let $d_y$ be a geometric distribution carried by that orbit and let $V_y$ be integrable for a fixed measure $\nu$ on the left quotient, with

$$ V_y(\pi(g))=c(g)d_y([R_g f]) $$

for every $g$. These conditions are required near $p$, with the same coefficient function $c$ for all those $y$. Then a single $h$ in the span of the finitely many restrictions on $K$ satisfies

$$ \int V_y\,d\nu=d_y([h]) $$

near $p$. This criterion leaves identification of a given orbital integral with the indicated quotient integral and the passage through the invariant recursion to separate arguments.
