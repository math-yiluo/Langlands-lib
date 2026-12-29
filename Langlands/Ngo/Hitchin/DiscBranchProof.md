# The integral branch through a specified closed point

`Langlands.Ngo.Hitchin.discBranch` proves
[`DiscBranchStatement`](DiscBranch.md). Let $P=\operatorname{Spec}k[[t]]
\times_X Z$ be the pullback of the finite flat cover to the given disc.

By [`normal_part`](DiscNormalPart.md) there is a normal integral component
$i:W\to P$ containing a point $z$ above the prescribed $y$. The composite
with the first projection is finite flat. By
[`branch_iso`](DiscBranchField.md) it identifies $W$ over the disc with
$\operatorname{Spec}A$, where $A$ is the local integral closure of $k[[t]]$
in a finite extension of $k((t))$. Write $q:\operatorname{Spec}A\to W$ for
the isomorphism.

Define $m=\operatorname{pr}_2\circ i\circ q$. The pullback square and the
compatibility of $q$ with the first projection give the required equality of
maps to $X$. Comparing the two projections shows that the induced lift of
$m$ to $P$ equals $i\circ q$. Since $i$ is both an open immersion and a
closed immersion, the lift has both properties.

Finally, $q^{-1}(z)$ maps to $y$ and specializes to the closed point of
$\operatorname{Spec}A$. Continuity of $m$ sends this specialization into the
closed singleton $\{y\}$. Thus the closed point maps to $y$ itself.
