# Level kernels by restriction of finite local types

This internal construction supplies level kernels for the interpolation of ordinary characters used in the finite spectral inversion problem of Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, especially (6.6).

Let $X$ be a subgroup of a finite product of groups $G_v$. Suppose a subgroup $K$ of $X$ maps into $H_v\subset G_v$ at each coordinate. If the left translates of $f_v$ by $H_v$ span a finite-dimensional space, then the left translates by $K$ of

$$
 f(x)=\prod_v f_v(x_v),\qquad x\in X,
$$

also span a finite-dimensional space. In `finite_product` the coordinate pullbacks of the local orbit spans are finitely generated. Their product in the algebra of functions on $X$ is finitely generated and contains all the indicated translates. This needs only containment of the projected subgroups.

For Hausdorff topological groups and locally compact $X$, `restrict` forms the compactly supported continuous kernel $f$ from the local compactly supported continuous functions. The proof first shows $X$ is closed. A compact neighborhood of the identity in $X$ has closed image in the product and agrees with $X$ near the identity. Local closedness there suffices for closedness of a subgroup. The product kernel has support in the product of the local topological supports by `tsupport_piTensor_subset`. Restriction along a closed embedding preserves compact support.

`pure` specializes this construction to the group of points satisfying the level height condition, using local compactness from the measure data. `LocalTypes` specifies the subgroups, the local finite orbits and admissibility of the unitary classes with prescribed central character on $K$. It also requires the projected products with arbitrary compact continuous middle test to lift to the global norm-one space after extension by the outside unit. The subgroups can depend on the kernel.

Assuming inversion invariance of the Haar measure, `LocalTypes.level` constructs a `LevelKernel`. The finite-rank proof applies `KernelRank.finite` to the restricted product using `finite_product`. The admissibility and lifting inputs are left explicit.
