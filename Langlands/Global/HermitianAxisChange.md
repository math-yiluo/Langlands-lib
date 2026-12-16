# Transport of the complementary orbit in displacement coordinates

Let $p=1-e$ and assume `IsComplementFrameTwist σ a d b e I`. Write $s$
for the choice of distinguished vector, $v_s$ for that vector and $t$ for
`rightFactor`, equal to $b^{-1}$ on the first axis and $1$ on the middle
axis. Two additive equivalences implement the change of coefficient.

* `twistVector` sends $(x,y,z)$ to $(bx,y,z)t$, fixing $v_s$.
* `twistCube` sends $(i,j,k)$ to $(σ(b^{-1})i,j,k)t$.

Here right multiplication acts on all three coordinates. Replacing $b$ by
$b^{-1}$ in either map gives its inverse. The different left factors
reflect the weighted displacement $L_a$ of `HermitianFrameAxis`. Indeed
$pd^{-1}σ(b^{-1})=pba^{-1}$ follows from the twist equation. Thus
`complementVector` identifies the projection of $v_s+L_d(\mathrm{twistCube}(x))$
with the image of $p(v_s+L_a(x))$ under `twistVector`.

Assume the congruence conditions `IsFrameCongruenceLevel` for both $a$ and
$d$. Involution stability and right lattice stability give `bijOn_cube` for
`twistCube` on $I^3$. By `frameUnitary_right`, the image of $pgv_s$ under
`twistVector` is the complementary projection of the transported isometry
applied to $v_s$. Applying `IsComplementFrameTwist.transport_mem` in both
directions proves `mem_complement_iff`, the equivalence of complementary
orbit tests on corresponding displacement coordinates.
