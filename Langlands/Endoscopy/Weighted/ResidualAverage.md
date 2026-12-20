# Averaging a finite grade test in a weighted Lie integral

`Langlands.Endoscopy.Weighted.ResidualAverageStatement` isolates the change
of variables at the start of the proof of Lemma 5.5 in J.-L. Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*,
§§5.2, 5.5–5.6, pp. 1785, 1792–94. The finite average is the one used
in §5.6. This step precedes the expansion into Levi terms.

Let a σ-compact topological group $G$ act continuously on a locally compact
Hausdorff Lie algebra $L$ over a nonarchimedean local field. Take a closed
orbit of $x$ and a right invariant locally finite Borel measure $\nu$ on
$G_x\backslash G$. Use `weightedLieIntegral` for $J_Y$, including the
Lie discriminant factor at $x$. Its weight is the volume, for the given
real additive Haar measure, of the convex hull of the finite family $Y(g)$
in a finite dimensional real normed space. The vertices descend to the
quotient and are invariant on the right by an open subgroup $K_0$.

Let $K$ be compact open in $G$, possibly different from $K_0$. A surjection
$\pi:K\to B$ with open kernel onto a finite group describes the action
on a finite additive group $A$. More precisely, the additive subgroup
$T\subset L$ is $K$-stable, and the additive map $p:T\to A$ has compact
open fibres in $L$ and satisfies $p(ky)=\pi(k)p(y)$. In the facet setting
$T$ is the depth lattice and $p$ is reduction to the grade. For a complex
function $\varphi$ on $A$ put
\[
 R\varphi(y)=\begin{cases}\varphi(p(y))&y\in T,\\0&y\notin T,\end{cases}
 \qquad \bar\varphi(z)=|B|^{-1}\sum_{b\in B}\varphi(bz).
\]
The statement asserts integrability of the weighted orbital integrand
for every such inflation. Write
\[
 M(k)=J_Y(y\mapsto R\varphi(k^{-1}y)),\qquad
 S(k)=J_{g\mapsto Y(gk)}(R\varphi).
\]
Then $M(k^{-1})=S(k)$ for all $k\in G$. The inverse comes from evaluating
the test at $g^{-1}x$ and translating $g$ to $gk$. Both functions are
integrable on $K$ for the given Haar measure $dg$ of $G$, and
\[
 \frac{1}{\operatorname{vol}_{dg}(K)}\int_K M(k)\,dg(k)
 =\frac{1}{\operatorname{vol}_{dg}(K)}\int_K S(k)\,dg(k)
 =J_Y(R\bar\varphi).
\]
The use of arbitrary equivariant finite reduction data makes the identity
independent of the construction of the facet lattices.
