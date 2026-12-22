# Stability in the quasi-split inner case

`InnerStabilityStatement` gives the induction step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.3, proposition
and proof on pp. 1190–1191. Use the inner twist with trivial character, a
stable inducing representation and a contour on which its weighted character
is defined. The conclusions express stability on compact input as vanishing
on the kernel of the stable orbital projection. In particular the ordinary
character on almost compact classes is tested after inclusion of compact
functions, as on p. 1190.

The two recursions are the Levi recursion of `CharacterMaps` in X.4.2 and the
endoscopic subtraction of `StableSystem` in VIII.2. For a single-group
spectral input $K$, write
$$
 C(K) = S.\mathrm{subtract}(D.\mathrm{compactInvariant}(K)).
$$
Here $D$ contains the ordinary and compact Levi maps, and $S$ contains the
transfer rows and coefficients for the chosen bottom Levi. Use the nodes
for that Levi and all the lower endoscopic groups in these recursions.
The stable subtraction uses lifts in the smaller groups. Where stability is
known by induction, their values depend only on the stable classes. All
orbital projections and maps use the Haar coordinates of `Tests`.

## Tempered characters and continuation

`TemperedLine` parametrizes a complex line of twists with the real parameter
$y$ giving unitary twists. The single-group trace formula input consists of
meromorphic non-invariant characters $K(s)$ on tests and their tempered rule
$$
 K(y)_h=\tau_y\circ p_{\rm st}\circ\phi_m^h .
$$
The trace $\tau_y$ is defined on the stable orbital quotient of $m$, so the
rule uses stability of the inducing trace. The compact theta recursion of
X.4.2 and the stability of ${}^c(S\theta)_m^g$ from the geometric theory of
VIII–IX appear as `recursion` and `stableTheta`. The latter is a kernel
condition on the actual subtraction of the projected theta row.

The first conclusion gives, for every node $h$ and class $x$,
$$
 C(K(y))_h(x)=\tau_y\big({}^c(S\theta)_m^h(x)\big).
$$
It also gives meromorphy of the left side in the line parameter and stability
at $g$ at the chosen regular point $z$. Regularity here means continuity at
$z$ on each input, which excludes arbitrary values at removable singularities.
The line argument allows $z$ off the real axis, as needed for twists tempered
modulo the centre.

## Heights and descent

`TemperedCoefficient` takes a line and a regular point for each parameter
$a$ of a contour with measure $\mu$. Its input $K$ before invariantization
is the coefficient of X.4.2 on tests,
$$
 K_h(b)=\int \exp(-e(a))\, K_a(z_a)_h(b)\,d\mu(a).
$$
The height pairing is included in $e$, with representatives on a periodic
contour. Integrability on each test is required. The second conclusion is
stability of $C(K)_g$.

For general inducing data the last implication makes the descent reduction
of p. 1191 explicit. The compact stable character at $g$ has the given finite
expansion in `CompactPiece.value`, each term a scalar times a character of
the preceding type on a constant term at $l$. The constant term must have
zero stable image on unstable input. Scalars allow both descent coefficients
and linear combinations of inducing representations. The inducing Levi
can change, so each term has its own endoscopic subtraction. This hypothesis
is the output needed from stable induction and compact descent, including
the passage from the single-group descent in X.4.2 to stable terms. The
statement does not establish this decomposition.

Use the inner comparison on p. 1189 as the displayed sum hypothesis
$$
 {}^c(SI)_g(f)=\sum_{l\le g} SI_l\big({}^c(S\theta)_l^g(f)\big).
$$
On the diagonal the chosen representative of theta is inclusion. At proper
Levis its stable image vanishes on unstable input by geometric stability,
and the ordinary stable characters descend by induction. It follows that
both the compact character and the ordinary one tested on compact input
vanish on the stable kernel. This implication requires no prior stability
of either character at $g$.
