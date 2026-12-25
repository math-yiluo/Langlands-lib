# Proof of the local boundary formula and the forward inclusion

`Langlands.Stabilization.Descent.descentBoundary` proves
`DescentBoundaryStatement`, the forward inclusion
$\operatorname{im}q_\infty\subseteq\ker q_0$ of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.7,
pp. 888–890, in the form isolated by `DescentBoundary`. The proof uses
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Local formula

The private lemmas `project_tau`, `middle`, `last` and `comparison` in the
namespace `DescentSquare.Ambient.Lifts` prove the first conjunct,
`Lifts.Comparison`, for every local datum.

The factorization $z_v\pi(x)=\zeta\pi(i)b\pi(k)$ gives
$\pi(\tau)=z_v^{-1}\zeta b$ for $\tau=xk^{-1}i^{-1}$, using commutation
of $\pi(i)$ with $b$ (`project_tau`). The preimage property of `Ambient`
supplies $t$ in `X.B` such that $s=\mathrm{sharp}_B(t)$ satisfies
$\mathrm{sc}(s)=\tau$.

Write $\sigma(s)$ for the action `Y.β σ s` on the covering torus. Denote
by $a,m,c,r$ the four middle cochain values from the table in
`DescentBoundary`, taken in the covering torus and in table order:
$a=\mathrm{incSharp}_B(\mathrm{one}(\sigma))$,
$m=\mathrm{sharp}_B(\mathrm{two}(\sigma))$, $c=\mathrm{three}(\sigma)$ and
$r=\mathrm{base}(\sigma)$. The proof of `middle` first establishes
$$
  \sigma(s)=(m/r)\,s\,a\,c.
$$
Apply the injective embedding `sc` of the covering torus into
$G_{\rm SC}$, which is equivariant. Substituting the table and cancelling
the two factors $y\sigma(y)^{-1}$ turns the right side into
$$
  \sigma(x)x^{-1}(xk^{-1}i^{-1})\,
       i\sigma(i)^{-1}\, k\sigma(k)^{-1}.
$$
Centrality moves $k\sigma(k)^{-1}$ past $\sigma(i)^{-1}$. Cancellation
then gives $\sigma(\tau)$, the image of the left side. In the commutative
covering torus the result reads $\sigma(s)/s=amc/r$, the middle component
of the desired boundary.

For the last component (`last`), write $g_X$ for the differential
`X.g : X.B → X.C`. The covering square `Ambient.cover` gives
$\mathrm{torus}(g_X(t))=\pi(\tau)$, so $g_X(t)=z_v^{-1}\zeta b$ by
injectivity of the torus embedding `torus`. By the square `sharp.squareG`
the last component of $\partial(1,s)$ is
$n(\mathrm{sharp}^0(g_X(t)))$. Applying $n\circ\mathrm{sharp}^0$ removes
$\zeta$: by `twist` its image under the injective map `ι` is
$\zeta/\theta(\zeta)=1$. The remaining product
$n(\mathrm{sharp}^0(z_v))^{-1}\,n(\mathrm{sharp}^0(b))$ agrees with the
last component of the ratio after cancelling the two occurrences of
$n(\mathrm{sharp}^0(z))$.

The first component lies in the trivial group `PUnit`. Thus the entire
ratio $\mathrm{total}/\mathrm{base}$ is the boundary of $(1,s)$
(`comparison`), and its class is one. Since `classOf` and the maps
`onH0` are homomorphisms, this is the equality of classes in
`Comparison`.

## Global implication

Let $u$ be given and take the triple, the adelic classes $A,B,C$ and the
global class $g$ supplied by the hypothesis. At each place `Components`
gives local lifts whose classes are the components of $A,B,C$ and of
`diag g`; the class equality of `Comparison` at that place and
extensionality of the restricted product give $ABC=\mathrm{diag}(g)$.
The product formula for $q_0$ and the three reduction equations give
$q_0(q_\infty(u))=\mathrm{reduce}(ABC)=\mathrm{reduce}(\mathrm{diag}(g))$,
which is $1$ by the hypothesis that `reduce` kills the image of `diag`.
