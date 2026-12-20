# Transport of a diagram's toral class into the Levi

`Langlands.Endoscopy.Weighted.diagramDescentTransport` proves
[`DiagramDescentTransportStatement`](DiagramDescentTransport.md). Write
$H$ for `n.group` and $\Phi$ for `leviLieTransport K f`, the differential of
$f:H\to M$ over $F$ followed by extension to $K$. The key step is to identify
the geometric orbit that controls the rational toral class $V$ of $H$.

## Proof

The lemma `diagramDescentTransport_of` combines the two transport statements.
The final theorem supplies their proofs
[`diagramToralTransport`](DiagramToralTransportProof.md) and
[`descentLeviTransport`](DescentLeviTransportProof.md). For the latter,
`isAffine_of_isAffineHom` gives the affineness of the total spaces of $M$ and
$H$ since both structure maps are affine over $\operatorname{Spec} F$.

First apply `DiagramToralTransportStatement` to $g,i,x$. The set of torus
images for these data is a singleton $\{Z_1\}$. Since the given $Z_0$ belongs
to that set, substituting $Z_0=Z_1$ lets us use the comparison for the very
vector that occurs in the target orbit $N\cdot Z_0$.

Now specialize that comparison to $n,f,e,N,y$ using `IsDiagramTorusTransport`.
Let $X$ be `diagramToralPoint n.datum K (e.toLinearMap.baseChange K x)`,
$V$ be `stableToralClass n.pin X` and $W$ be
`diagramTorusImages n n.pin.toSplitPinning.inclusion X`. The comparison gives
three facts.

1. The geometric set $W$ is nonempty.
2. A rational vector $Y$ lies in $V$ exactly when $\operatorname{Ad}(r)Y_K$
   lies in $W$ for some $r\in H(K)$, where $Y_K$ is its scalar extension.
3. For each $w\in W$ there is an $a\in N$ with
   $a\cdot Z_0=y^{-1}\cdot df_K(w)$. The action here is definitionally
   `GroupScheme.adjoint` by `GeometricLie.geometricAdjoint`.

These facts supply the geometric hypotheses of `DescentLeviTransportStatement`.
The closed subgroup hypothesis, the equality $f(H(K))=yNy^{-1}$ and the
representative properties of $S$ pass directly to it. It gives a bijection
from $V$ to the Galois-fixed vectors in $y\cdot(N\cdot Z_0)$ via $\Phi$.
For every $r\in H(F)$ and every rational Lie vector $Y$ it gives
$\Phi(\operatorname{Ad}(r)Y)=j(f(r))\cdot\Phi(Y)$, where $j$ extends points
from $F$ to $K$. It also identifies `rationalConjugate j N y` with
$j(f(H(F)))$ and shows that $\Phi(S)$ meets each orbit of this group in the
target exactly once. Only $W$ needs a geometric witness. If $V$ is empty,
the bijection forces the target to be empty as well.

## Relation to descent

In J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 152 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`),
$\Xi[y]$ represents classes in the $\mathrm{sc}$ Lie algebra before the
central shift. The descent formula uses $\bar\psi[y]^{-1}(X_Z^*+X)$ for
$X\in\Xi[y]$. The theorem applies once the shifted class and its
representatives are given in the Lie algebra of $H=M_{y\eta y^{-1}}$, with
$f$ the inclusion into $M$ and $N=M_\eta(K)$. Its final conclusion supplies
the representative condition at this $y$ in
[`DescentParametrizationStatement`](DescentParametrization.md).
