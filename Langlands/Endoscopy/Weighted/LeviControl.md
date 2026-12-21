# Absolute convergence at a shifted Levi point

`LeviControlStatement` is a criterion for the inner integrals in
centralizer descent. Its motivation is the shift of the orbital integral
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186 and II.1.5, pp. 194–196, and the integration
in stages of Arthur, *The local behaviour of weighted orbital integrals*,
§6, pp. 250–251. This module states a derived lemma without proof.

Let $G$ act by twisted conjugation on $X$, and write $H$ for the image
of the Levi $M$ under $j$. `LeviControl` asks for the compatible Haar
and quotient measures of `OuterMeasures` with small subgroups $A$ in
$M$ and $Z$ in $G$, and fixes the measure $\nu$ on $Z\backslash G$.
In particular $Z\subset H$. It requires a topological twisted space $Y$
for $M$, equivariance of $\iota:Y\to X$ for both actions and a chart
`ContractingRadical` with radical $N$. A compact set $K_0$ gives
$G=HNK_0$. The point is $p=\iota(zy)$ with $z$ central in $M$. A
continuous conjugacy invariant $\pi$ on $Y$ with locally compact
Hausdorff target satisfies `IsolatedRadical` on the fiber of $\pi(zy)$.
For every Schwartz–Bruhat test on $Y$ assume integrability of its
orbital integrand at $y$ with character $\omega\circ j$ on the chosen
representatives of $A\backslash M$.

Assume $Z$ fixes $p$ and $\omega$ is trivial on $Z$. Take a
Schwartz–Bruhat test $f$ on $X$ and a weight $v$ on $G$ invariant on
the left by $Z$. Suppose a compact open subgroup $K$ lies in the kernel
of $\omega$, fixes $f$ under conjugation and satisfies $v(mgk)=v(g)$
for $m\in H$, $k\in K$. Then the weighted integrand on $Z\backslash G$
is integrable with respect to $\nu$.

Indeed, apply `CompactIncidenceStatement` with the compact support of
$f$ and project the resulting compact set to $H\backslash G$. For fixed
$g$ the function
$$
y'\longmapsto f(g^{-1}\iota(zy')g)
$$
is Schwartz–Bruhat. Restricting the closed chart to radical coordinate
one gives a closed embedding, and the other two transformations are
homeomorphisms. Centrality moves $z$ past the Levi conjugation, so the
unshifted integral hypothesis applies to this test. These are the two
bounds used in `LeviFiberIntegrabilityStatement`. Only the first uses
$K_0$. The subgroup $K$ can depend on the test and the weight.
