# Adjacent limit traces on the root kernel

Let the inverse Cayley Cartan of a rank-one wall be compact in a connected group.
Write $T$ for the common tangent inclusion and $N$ for the compact normal.
`exists_wallLogarithm` gives the wall point $b$ a logarithm $Tu+n\pi N$ with
$n\in\mathbb Z$. Indeed the compact Cartan exponential is surjective, and
`exp_inverseCayleyRoot_eq_one` makes twice the imaginary normal coordinate
an integral multiple of $2\pi i$. By commutativity on the Cartan and
`corootSign_eq_exp`, `exp_wallLogarithm` gives
$b=\exp(Tu)\,\mathrm{corootSign}^n$.

For adjacent positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$,
`wallKernelSum` sums `wallKernelTerm` at $j^{-1}Tz$ over compact Weyl elements
pulling $N$ back to either generator $\pm H_\beta$. The pullback of the root
under $j^{-1}$ is the inverse Cayley root up to sign, so these arguments belong
to $\ker\beta$ by `wallNormalFiber_kernel`.

Under the connected real points, limit and trace density hypotheses of
`adjacentLimitWall_residual`, `adjacentLimitWall_kernel` gives the following
formula on the split ray for any such logarithm, all sufficiently small $z$
and every positive normal parameter $t$.

$$
\sqrt{|D|}\,(\Theta_1+\Theta_2)
= -2(-1)^q (-1)^{|P|}\epsilon^n\,\mathrm{wallKernelSum}(u+z).
$$

Here $D$ is the Weyl discriminant at the ray point, $q$ is half the dimension
of the noncompact directions modulo the split component (natural number
division), $P$ is `wallPairedRoots` and $\epsilon$ is `wallResidualSign`.
This is a consequence of `compactWallResidualTerm_eq_kernel` applied to each
Weyl term of the residual formula. Nonvanishing follows from
`eventually_wallResidual`. The two orientations give powers $n$ and $-n$ of
$\epsilon$, which agree by `wallResidualSign_sq` for the common Harish-Chandra
parameter. The shared factor can therefore be taken outside the sum.
