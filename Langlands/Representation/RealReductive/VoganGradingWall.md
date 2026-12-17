# The centralizer of a generic point on a restricted root hyperplane

`IsGenericWallPoint` specifies a point of $\ker\alpha$ at which every
vanishing restricted root is proportional to $\alpha$. For a nonzero
linear form $\alpha$ such a point exists by avoiding finitely many proper
hyperplanes in the kernel. A form vanishing on the entire kernel is
proportional to $\alpha$ by evaluating on a vector outside the kernel.

For a minimal pair and reduced $\alpha$, `IsGenericWallPoint.roots`
shows that the vanishing roots are among $\pm\alpha,\pm2\alpha$.
For a positive multiple $r\alpha$ which is a root, evaluating each root
on the other's coroot gives positive integers $2r$ and $2/r$ with product
four. Reducedness excludes $r=1/2$. Negating the root covers negative
multiples.

`IsGenericWallPoint.decompose` applies the restricted weight decomposition
of a centralizer from `ChamberPointRootKernel`. It expresses any commuting
real Lie algebra vector as a weight-zero vector plus $u+\theta v$ and
$s+\theta t$, where $u,v$ have weight $\alpha$ and $s,t$ have weight
$2\alpha$. The Cartan involution identifies the positive and negative
weight spaces in each pair. This is an internal consequence of restricted
coroot integrality and the eigenspace decomposition.
