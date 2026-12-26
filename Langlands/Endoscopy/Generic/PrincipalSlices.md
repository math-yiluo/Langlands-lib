# Principal regular slices from a single patch

`PrincipalSlicesStatement` gives two ways to verify `OrbitRow.RegularSlices` in `PrincipalLie`. The first uses the freedom to rescale the regular measures in `SignedFamily`. The second uses the ordinary transports of `PrincipalRowGeometry` at its distinguished row. Both are consequences of orbit measure comparison and the definition of a regular slice.

Fix a row $A$ with terms indexed by $l$ and a character germ $D$ whose regular distributions are the unweighted integrals of orbit terms $N_r$. Work with two-sided Haar measure on the acting group. Choose a regular label $r_0$, a row index $j$, and a compact open patch $U$ with indicator $\phi$. Require $D_{r_0}(\phi)\ne 0$ and $D_p(\phi)=0$ for all other regular labels. Along the square ray of $s$, assume that eventually every row orbit except $j$ misses $U$ after dilation and that

$$
 w_j (\operatorname{dilationRadius}(s)^{D.\mathrm{dim}})^n
 \operatorname{slice}_j(s,n,U)=\delta D_{r_0}(\phi),\qquad |\delta|=1.
$$

For each $r\ne r_0$ use a continuous linear automorphism equivariant for a topological group automorphism. It must permute the regular representatives up to conjugacy, taking label $r_0$ to $r$, and permute the row representatives up to conjugacy. The choices may depend on $r$.

* For positive rescaling assume the group automorphism preserves Haar measure and the row weight at the image of $j$ is nonzero. Then there are positive $a_r$ with $a_{r_0}=1$ and phases $\Delta_r$ with $\Delta_{r_0}=\delta$ such that the same row has regular slices for the germ with regular terms $a_rD_r$ and phases $\Delta$.
* For fixed measures require the indicated `OrbitTransport` for each regular representative and `RowTransport` with multiplier one for the row. Then the original germ has regular slices with constant phase $\delta$. In particular the ordinary comparison uses $\delta=1$.

The conditions do not require formulas for every slice volume. They still require the one patch calculation, and the symmetries must be supplied in each application.
