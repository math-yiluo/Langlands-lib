# Diagram coboundaries on the spin torus

`Langlands.Endoscopy.Real.realEllipticKernel` proves
[`RealEllipticKernelStatement`](RealEllipticKernelStatement.md) for $m>0$
and any commutative group $C$. Write $X$ for the spin weight lattice,
$u_i$ for the $m$ ordinary axes, $u_\ast$ for the last axis (`axis none`)
and $s$ for `halfSum m`. We write the weights multiplicatively, as in Lean.
For a point $t:X\to C$ the equation
\[
  t\,(d\circ\theta)=d
\]
has a solution $d:X\to C$ among group homomorphisms exactly when
$t(u_i)=1$ for every ordinary axis.

By `EllipticSpin.diagram_apply`, the involution sends $x$ to
$x/u_\ast^{x(2e_\ast)}$. Each ordinary axis vanishes on $2e_\ast$,
so $\theta(u_i)=u_i$. Evaluating the equation at $u_i$ and cancelling
$d(u_i)$ gives necessity.

Conversely, suppose all $t(u_i)=1$ and put $z=t(s)$. Since $m>0$ we can
use the coroot $g=e_0-e_\ast$ given by `generator (some 0)`. Compose
`EllipticWord.pairing` at $g$ with `zpowersHom` at $z^{-1}$ to get
\[
  d(x)=(z^{-1})^{x(g)}.
\]
The pairing $u_\ast(g)=-1$ gives $d(u_\ast)=z$ without extracting a
root in $C$. The equation holds on each $u_i$ by fixedness and the
hypothesis. On the half-sum, `halfSum_twice` gives $s(2e_\ast)=1$, so
\[
  t(s)d(\theta(s))=z\,d(s/u_\ast)=z\,\frac{d(s)}{z}=d(s).
\]
These weights are precisely the `coordinate` basis. The product expansion
`weight_product` expresses every weight as a product of integer powers of
them. Both sides of the equation preserve products and integer powers,
which proves equality on all of $X$.

For $C=\mathbb C^\times$ this supplies the criterion used by
`EllipticKernel.adjust` to choose a diagram-fixed representative in the
[diagonalizer construction](RealEllipticKernelStatement.md#preserving-the-chosen-embedding).
