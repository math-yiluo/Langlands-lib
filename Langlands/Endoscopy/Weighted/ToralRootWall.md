# Stabilizer on one root hyperplane

For a toral point $Z$ over a field, `ToralRootWall Z i` means that the root
$\alpha_i$ vanishes at $Z$ and all vanishing roots are $\pm\alpha_i$. Suppose
the order of the Weyl group is invertible in the field. For a set $S$ of
roots containing $i$, `ToralRootWall.stabilizer` shows that a member of
`leviWeyl D S` fixing $Z$ is the identity or the reflection in $\alpha_i$.
Both elements fix $Z$ by the reflection formula.

This is the single hyperplane variant of the argument in `ToralCentralizersProof`.
First suppose the element $g$ fixes $\alpha_i$ as a lattice vector. If it is
nonidentity, `Langlands.Ngo.exists_root_sum_pow_smul_eq_zero` gives a root
$\beta$ with zero sum under the powers of $g$ over a full period. Applying
$Z$ yields $\operatorname{ord}(g)Z(\beta)=0$. The order divides the Weyl
group order, so $\beta=\pm\alpha_i$ and $g$ fixes it. Pairing the original
lattice sum with $\beta^\vee$ now gives $2\operatorname{ord}(g)=0$ in
$\mathbb Z$, a contradiction.

In general $g$ carries $\alpha_i$ to another vanishing root. If it sends
$\alpha_i$ to its negative, the product of $g$ with the reflection fixes
both $Z$ and $\alpha_i$, reducing to the first case.
