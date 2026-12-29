# A real Rao slice and its orbital measure

`RealRaoMeasureStatement` gives a criterion for the integral with
density $\sqrt{|J(x)|}\,dx$ in Arthur, *The local behaviour of weighted
orbital integrals*, pp. 246–247, following R. Rao. The criterion uses
the field-independent determinant construction of `RaoForms` and the
neutral quotient of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue I*, II.1.2, pp. 185–186. The ordinary unipotent case
motivates the hypotheses. The target can be a real twisted orbit.

Write $A=M(\mathbb R)$ for an affine real group of finite type on real
points and $T_g(y)=g^{-1}y\tau(g)$. Fix a closed embedding $j:P\to A$
of a second countable locally compact Hausdorff group with its Borel
structure, a compact subgroup $K$ with $A=j(P)K$, two-sided Haar measure
on $A$, Haar measure on $K$ and additive Haar measure $dx$ on a finite
coordinate space $V=\mathbb R^\alpha$. Suppose $\xi:V\to A$ is proper
and takes a neighborhood of $x_0$ into the orbit $S$ of $p$.

Use a finite-dimensional real Lie algebra with a symmetric nondegenerate
invariant pairing $\beta$. The filtration steps of degrees at least
$-1,0,2$ are modeled by $U,\mathfrak p,i(V)$, with $i$ injective and
$$
i(V)=U^\perp\subseteq\mathfrak p\subseteq U,\qquad
[\mathfrak p,U]\subseteq U,\qquad [i(x_0),U]=\mathfrak p^\perp .
$$
Here the last equality uses the image of the bracket map. The polynomial
$J$ is `RaoForms.orbitPoly`, the determinant of
$(a,b)\mapsto\beta([i(x),a],b)$ on $U/\mathfrak p$ in the chosen
quotient basis.

For each $q\in P$ assume a Lie automorphism preserving $\beta$ and
carrying $U$ into itself, acting by $R$ on $\mathfrak p$ and by $T$
in the coordinates $i$. Require
$$
\xi(Tx)=T_{j(q)}(\xi(x)),\qquad \Delta_P(q)=|\det R|^{-1}.
$$
The modulus here multiplies left Haar measure under pushforward by
right translation. This convention corresponds to the inverse adjoint
action in the slice coordinates.

Then $J(x_0)\ne0$ and $\sigma=\xi_*(\sqrt{|J(x)|}\,dx)$ is finite on
compacts, charges $S$, and transforms by $\Delta_P$ under $T_{j(q)}$.
Its compact average $\nu$ by $T_k$ is regular and invariant. For any
smooth affine twisted centralizer model and compatible measure on the
quotient by its neutral real points, the orbital image $\rho$ is finite
on compact sets and equals a positive finite multiple of $\nu|_S$.
Restriction allows the full slice to meet other orbits.

For a continuous unitary character and a continuous test supported in
a compact $L$ with absolute value bounded by $b$, the character-weighted
orbital integrand is integrable with integral of the norm at most
$b\rho(L)$. It is zero for characters nontrivial on the neutral subgroup.
The criterion assumes the specified geometric slice and action data.
