# Integral descent for a two-element inertia orbit

This argument serves the geometric comparison at discriminant order one in Halleck-Dubé, Lemma 16.20, pp. 158–159. The group is affine over a local field of odd positive characteristic $p$ and has a supplied integral model. Let $I$ be inertia and let $Q$ be a ramified root stage. Suppose an integral geometric point $x$ is fixed by the inertia subgroup fixing the distinguished root value. Let $H$ be a closed subgroup of geometric points such that $x(\sigma x)^{-1}\in H$ for all $\sigma\in I$.

`exists_fixed_mul` produces an integral $c\in H$ such that $cx$ is fixed by inertia. The group is assumed locally of finite type here. Choose $\tau\in I$ moving the distinguished value. Since its square is unramified, each inertia element fixes or interchanges the two translates $x,\tau x$. It acts accordingly on $d=x(\tau x)^{-1}$ by the identity or inversion.

`extend_point` enlarges the finite field to contain $d$ by intersecting its open stabilizer with the fixing subgroup of the field. This preserves the prescribed inertia kernel. `ramifiedIntegralPoints` is the image in the geometric group of the integral subgroup over such a finite stage. This image is compact by continuity of scalar extension for the spectral topology. It contains $d$ by the integral point comparison over the stage.

Write $p^n=2m_n+1$. Compactness gives a cluster point $c$ of $d^{m_n}$ in this image. On an ultrafilter converging to that point, the squares converge to $d^{-1}$ by the power decay of `InertiaDefectPower`. Thus $c^2=d^{-1}$. Closedness gives $c\in H$, and continuity shows that inertia fixes or inverts $c$ as it does $d$. In the interchange case $c^{-1}\tau x=cx$, as required. This proof also works if the two translates coincide.
