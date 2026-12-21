# Upper middle perverse bound under affine direct image

`AffineUpperStatement` specializes Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Théorème 4.1.1, pp. 102–103. The base field is finite or an algebraic closure of a finite field, and its characteristic differs from ℓ. The target $X$ is separated of finite type over the field. The map $f:Y\to X$ is affine and locally of finite type.

Given `PushStable ℓ f`, the functor `push ℓ f h` restricts $Rf_*$ to the bounded constructible categories with condensed $\overline{\mathbf Q}_\ell$ coefficients. The statement asserts that it carries `le ℓ Y n` into `le ℓ X n`. Thus a nonzero geometric stalk of $\mathcal H^i(Rf_*K)$ at $x$ requires
$$
i+\dim\overline{\{x\}}\le n
$$
whenever the corresponding inequalities hold for $K$ on $Y$. The integer cut comes from applying right t-exactness to $K[n]$ and commuting direct image with shifts. The hypothesis `PushStable` supplies bounded constructibility for the restricted functor. It makes no assertion about dimensions of supports.
