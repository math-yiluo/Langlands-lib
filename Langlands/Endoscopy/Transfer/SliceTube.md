# Extension of auxiliary tests from a semisimple slice

`Langlands.Endoscopy.Transfer.Descent.SliceTubeStatement` addresses the
construction of a test on the auxiliary group in the stable lifting step
of [semisimple descent](SemisimpleDescent.md). All groups are taken on
rational points over a nonarchimedean local field. Write $H$ for the
ambient target, $M$ for the connected centralizer in a slice, and $J_H$
and $J_M$ for the two auxiliary groups. The action $a(g,x)$ on an auxiliary
group is twisted conjugation through any lift of $g$.

`TargetSlice` specifies closed embeddings $j:M\to H$ and
$b:J_M\to J_H$. The map $j$ is the group inclusion in the slice coordinates
and $b$ lies over $m\mapsto j(m)\sigma$ for the semisimple point $\sigma$.
It intertwines the actions via $j$ and central translations via an
identification of the two auxiliary kernels respecting the characters.
Fix a clopen subset $W$ of $J_M$ stable under translations by its auxiliary
kernel. The additional condition `IsChart` has two parts.

* $(g,x)\mapsto a(g,b(x))$ is open from $H\times W$ to $J_H$.
* For every sufficiently small $k\in H$, if $a(k,b(x))=b(y)$ for some
  $x,y\in W$, then $k\in j(M)$.

For every lower auxiliary test $f$ and every neighborhood of the identity
in $H$ there exist a compact open subgroup $K$ in that neighborhood and
an upper auxiliary test $g$ with

$$
 g(a(k,b(x)))=f(x)\qquad (x\in W,\ k\in K).
$$

The test vanishes outside this tube of conjugates. Both tests transform
by the inverse central character and have compact support after
projection in the sense of [Auxiliary.testSpace](../SimultaneousTransfer/Stable.md).

This internal extension statement separates a topological construction
from comparison of measures and rational classes. Openness allows a
locally constant function to descend through the tube map. Control of
small conjugators together with local constancy and compactness modulo
the center allows a single subgroup to work for every $x$ in $W$.
The statement assumes the slice coordinates and chart properties. It
makes no assertion yet about equality of stable orbital integrals.
