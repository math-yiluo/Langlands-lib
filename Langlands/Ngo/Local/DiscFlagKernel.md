# Scaled toral directions in an adjoint lattice

`Langlands.Ngo.Local.DiscFlagKernelStatement` is a pairing estimate for
the fixed flag dimension problem in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.7, pp. 46–47. It isolates the effect of clearing poles
in the two families of commuting directions in `DiscFlagIndexStatement`.

Let $K$ be an algebraically closed extension of $k$. Put $O=K[[t]]$,
let $E$ be the separable closure of $K((t))$ and let $D$ be the integral
closure of $O$ in $E$. The scalar structures on these rings are compatible.
Fix a split pinning, its characteristic map and finite Lie coordinates.
Suppose a toral point $x$ with free Weyl orbit and Galois-stable orbit
corresponds to a toral Lie vector $\xi$ over $E$, and $g\in G(E)$
conjugates $\xi$ to an integral Lie vector $Y$ over $O$. Let $S$ be a
matrix over $k$ preserved by the adjoint matrix of $g$ over $E$.

Let $V,W$ be matrices over $O$ with $r$ columns in the given Lie
coordinates. Suppose every column over $E$ is $t^h$ times the image
under $\operatorname{Ad}(g)$ of a toral Lie vector over $D$. Then
$W^\mathsf{T} S V=t^{2h}H$ for some matrix $H$ over $O$, and
$$
  \operatorname{rank}_K(H\bmod t)+c(x)\leq \operatorname{rank}_{\mathbb Z} X^*(T).
$$
Here $c(x)$ is the codimension of the fixed space for the cameral
monodromy at $x$. The integer $r$ need not equal the torus rank.
The integral lifts of the normalized columns are hypotheses. Establishing
them for a particular lattice requires further information on its generators.
