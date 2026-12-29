# From a smooth extension to a centrally projected test

The central test spaces of Arthur, *A stable trace formula I*, §3, pp. 38–39, motivate this lifting criterion. Write $B=G(\mathbb A_F)$, $H=G(\mathbb A_F)^1$ and $Z$ for the closed central subgroup of a `CentralDatum`. Suppose the height domain $D=ZH$ is closed and the given measure on $Z\cap H$ is Haar. Take $G$ affine, locally of finite type and smooth of relative dimension $d$.

Let $p$ on $D$ have compact support modulo $Z$ and transform by $\zeta^{-1}$. Suppose its restriction to $H$ agrees with the restriction of an adelically smooth $g$ on $B$. Then `lift_of_extension` constructs an adelic test $f$ whose norm-one restriction projects to $p$ on all of $D$. The extension $g$ may have noncompact support and is unconstrained by a character law outside $H$.

For `representatives` take compact representatives for the support of $p$ and cover them by the image of a compact subset of $Z\times H$ under multiplication. This is possible since multiplication is a continuous open surjection onto $D$. For a point $x\in H$ of nonzero value, the resulting factorization is $x=zwy$ with $z,w\in Z$ and $y$ in a compact set of second coordinates. Since $zw=xy^{-1}$ also lies in $H$, this gives compact representatives modulo $Z\cap H$.

The continuous group isomorphism `ambientKernel` identifies the kernel in $H$ with $Z\cap H$ in $B$. Push the given measure through this isomorphism, preserving right invariance. Regularity follows from Haar invariance and finiteness on a compact neighbourhood. `kernel_cutoff` applies `adelic_cutoff` and changes variables back to the original measure.

For the resulting cutoff $a$, set $f=ag$. This is a test by `cutoff_mul_test`. For $x\in H$ the integrand $f(zx)\zeta(z)$ equals $a(zx)p(x)$. Its integral equals $p(x)$ by normalization when $p(x)\ne0$, and vanishes otherwise. The central shift in `CentralFibre.project` cancels the inverse character in the transformation law of $p$, giving the full assertion. Existence of the smooth extension remains a hypothesis.
