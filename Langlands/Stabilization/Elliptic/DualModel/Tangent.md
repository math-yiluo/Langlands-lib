# Tangent vectors of polynomial curves and the roots of the dual group

`coroot_of_curve` is the converse of `exists_rootCurve`, in the Chevalley coordinates of the
complex dual group $\widehat G$. Let $y\neq 0$ in $Y$ and let $u$ be an injective
polynomial one-parameter subgroup (`PolyCurve`) with values in the matrices of $\widehat G$,
on which the dual torus acts by
$$t(\kappa)\,u(r)\,t(\kappa)^{-1}=u(\kappa(y)\,r).$$
Then $y$ is a coroot of `D`, that is, a root of $\widehat G$.

The proof turns the curve into a Lie algebra element:

1. `polynomial_mem_affineRange`: the invertible matrix `toGL` over $\mathbb C[X]$ lies in the
   image of the closed embedding on $\mathbb C[X]$-points. Each equation of the image
   (`mem_affineMatrix_range_iff_zeroLocus`) gives a polynomial in $X$ vanishing at every
   complex number.
2. Specializing $X\mapsto\varepsilon$ gives a point over the dual numbers
   $\mathbb C[\varepsilon]$ which reduces to $1$ modulo $\varepsilon$, so it lies in the Lie
   algebra kernel `lieKernel`. Its Lie matrix (`ChevGroup.lieMat_apply`) is the velocity
   $u'(0)$, nonzero by `velocity_ne_zero`, using `snd_aeval_eps` and
   `fstHom_comp_aeval_eps`.
3. Differentiating the torus relation (`velocity_scale`) shows that $u'(0)$ is a weight
   matrix of weight $y$ for the diagonal torus (`ChevalleyData.IsWeightMatrix`). Here
   `eq_zero_of_forall_dualTorus` compares weights.
4. A nonzero Lie element of weight $y\neq 0$ forces $y$ to be a root
   (`ChevGroup.exists_root_of_isWeightMatrix`).

`affineMatrix_injective` (a monic representation is injective on points with values in any
algebra) identifies the reduced point with the identity.
