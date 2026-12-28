# One branch per pair in a finite graph union

Take nonempty $X$ and a measurable nonempty parameter subset $U$ of $Z$.
The spaces have topologies and measures $dx,dz$, and the diagonal of
$Z$ is measurable in the product. Let $f_i\colon X\to Z$ be finitely
many measurable embeddings pulling $dz$ back to $dx$. On a measurable
region $A_i$, each $f_i$ is continuous and has values in $U$. Give each
index a measurable complex weight $w_i$ bounded on $A_i$.

`GraphBranchesStatement` gives invertible Cartan branches indexed by
the same list, using the pullback of $dz$ to $U$. Each branch has
region contained in $A_i$, weight $w_i$, and continuous parameter map
on its region given there by $f_i$ with codomain restricted to $U$.
For $x\in X$ and $z\in U$, a pair $(x,z)$ occurs on the original
graphs over the $A_i$ exactly when it occurs on a unique branch.
If all active indices at each point have distinct values there, the
branch regions are exactly the $A_i$.

In the ordinary Lie comparison of AGIKMS, Appendix D.3, pp. 183–185,
this allows overlapping descriptions on the source and preserves the
open regions of the distinct stable graphs on the target.
