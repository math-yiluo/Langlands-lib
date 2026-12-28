# Changing the basis on a root ray

This is a linear algebra step for constructing measures in the split archimedean calculation of AGIKMS v3, §1.7 and Theorem 1.8.1. For a function $f$ on directions with values in the real units, `RootBases.dilate` multiplies the basis of the weight space of $\beta$ by $f(\operatorname{rootRay}(\beta))$. Every multiple on a given ray therefore has the same factor.

`cartanPaired_dilate` shows that a Cartan paired basis remains paired if $f$ is even. Independence of weight spaces forces the weight of the partner to be $-\beta$, and the Cartan differential is real linear. The same independence, applied to the sum of the spaces on a ray, proves `ray_of_mem` for any individual basis vector.

When the transported inversion space is the ray space for $\alpha$, `dilate_inversion` places each inversion basis vector scaled by $f(\alpha)$ in the new inversion basis. It uses `mem_inversionBasis` in both directions, with no choice of a common ordering. `SplitRadical.dilate_mem` then applies linearity of `integrationCoord` and its compatibility with the exponential. Thus the scaled upper parameters give exponentials of the new basis in the target chart.
