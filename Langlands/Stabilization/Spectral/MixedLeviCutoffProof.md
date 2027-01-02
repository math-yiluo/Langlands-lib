# Absolute convergence of the mixed pairing on the norm-one Levi

`mixedLeviCutoff` proves `MixedLeviCutoffStatement` by applying the two
chart estimates directly on the norm-one Levi. The construction of the
first estimate follows
`exists_integrable_relativeTruncation_mul_of_squareIntegrable` in
`AdelicLeviPairingKernelOfFunctions`.

Apply `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` to
`relativeTruncationRapidDecay`. This gives a threshold $c_0$ before the
choice of $R\subsetneq Q$ or either inducing form. Fix such a pair of
parabolics, square-integrable inducing forms $\varphi,\psi$ for $Q$ and
a truncation parameter $T$ with $\alpha(T)>c_0$ for every simple root.
Continuity and parabolic quotient invariance of the forms, together with
the truncation lemmas, give measurability and left $R(F)$-invariance of
both $\Lambda^{T,R}\varphi$ and $\psi$.

The $R$-constant term of $\varphi$ is automorphic, and its relative
truncation equals $\Lambda^{T,R}\varphi$. This identity transfers the
torus decay estimate to the first factor. The proper inclusion $R\subsetneq Q$
allows `exists_interpolation_relativeTruncation_of_squareIntegrable` to
give interpolation coefficients $\ell_j$ with strictly negative relative
rates $D_\beta$. Using invariance under the unipotent radical,
`hasRapidChartBound_of_interpolation` combines interpolation and decay
to give a rapid chart bound with multiplier $\sum_j|\ell_j(a)|$.

On the same charts `hasModerateChartBound_of_squareIntegrable` bounds
$\psi$ with multiplier $|a^{\rho_R}|$, the norm of the half-modulus.
After this factor is extracted, the remaining split-direction bound is
$1$, so the polynomial degree and all relative rates can be set to zero.
The combined rates satisfy $D_\beta+0<0$ in every relative simple root
direction. Thus `exists_lintegral_leviPairingKernelOf_le` applies with
the compact set of right translates $\{1\}$. The zero twist vanishes
on every projected coroot and hence satisfies the smallness condition.
At translate $1$ the resulting finite bound is for the integral of the
kernel norm over the specified fundamental domain in $M_Q(\mathbb A_F)^1$.
