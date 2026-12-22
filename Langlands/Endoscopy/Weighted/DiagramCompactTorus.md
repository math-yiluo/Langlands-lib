# The rational torus of the compact endoscopic element

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1,
p. 147, writes a compact regular argument as $\gamma=\exp(Y)\epsilon$
with $Y$ in the rational Lie algebra of the connected centralizer of
$\epsilon$. `DiagramCompactTorusStatement` isolates the torus needed
to construct this logarithm from the commuting group factors of §4.2,
pp. 141–142. The torus calculation uses the direction of the isogenies
in §5.3, p. 151.

In geometric coordinates on the endoscopic group `D.H`, assume
$\gamma=u_0\epsilon$ with commuting factors. The point $\gamma$ is
rational for the central twist and belongs to a geometric conjugate
of the reference maximal torus (`DiagramReference.Toral`). Its full
geometric centralizer is commutative. The factor $u_0$ is Galois fixed
and topologically unipotent in the topology of geometric points.
Fix an unramified diagram `Q` at $\epsilon$ and assume the original
Levi `D.G` satisfies the Waldspurger bound.

`DiagramCompactTorus Q gamma u₀` gives a rational maximal torus
$R$ of `Q.pair.E`, the connected centralizer of $\epsilon$. Its
composite inclusion in `D.H` is maximal and has image on geometric
points equal to the full centralizer of $\gamma$. This image contains
$\epsilon$, and $u_0$ lifts to a rational topologically unipotent
point of $R$. The torus itself satisfies `WaldspurgerGroupBound`.
Only the diagram is assumed unramified. The torus $R$ can be ramified.

Here is the reason to expect descent. A maximal torus containing
$\gamma$ lies in its commutative centralizer. Since a maximal torus is
self-centralizing, equality follows on geometric points. Galois acts
on $\gamma$ by central multipliers, so it preserves this torus.
Both commuting factors belong to it. Connectedness therefore places
the descended torus in the neutral centralizer of $\epsilon$.
The topology induced on its rational points by the geometric embedding
reflects convergence of the powers of $u_0$.

For the bound, $R$ and `Q.pair.B` are geometrically conjugate maximal
tori of the connected centralizer. The latter torus is isogenous to
`Q.torus.W` by the restriction of `Q.pair.π`. Over an algebraic closure,
the two tori of equal dimension are isomorphic as split tori.
Consequently every geometric split torus tested for $R$ embeds into
`D.G` through `Q.torus.W`, and the Lie dimension of $R$ is at most
that of `D.G`. This accounts for both inequalities in the bound
without a further hypothesis on the endoscopic group.
