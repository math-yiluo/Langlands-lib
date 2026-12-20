# Dilation and inversion on cuspidal Lie algebra tests

`LieFourier.transform` sends a cuspidal test to the germ of its Fourier transform. The construction supplies the dilation and inversion steps for the regular elliptic approximation used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.1(2), pp. 74–75, and I.4.12, p. 100.

The Lie algebra enters as a finite-dimensional vector space $V$ with its module topology over a nonarchimedean local field $F$. One specifies a nontrivial unitary additive character $\psi$, a symmetric nondegenerate bilinear form $B$, and an additive Haar measure $\mu$. The operator on Schwartz–Bruhat tests is `pairingFourierSB`, with value

$$\widehat f(Y)=\int_V\psi(B(Y,X))f(X)\,d\mu(X).$$

`LieFourier` requires stability of the chosen cuspidal subspace under this Fourier transform and all dilations $f_s(X)=f(s^{-1}X)$. Its germ map $J$ on cuspidal tests is surjective with dilation-stable kernel. No group action or orbital integral formula is assumed in the definition of $J$.

`onGerms` sends $Jf$ to $J(f_s)$. The kernel condition proves independence of the lift, and dilation by the inverse is a left inverse. `transform_scale` uses `pairingFourierSB_scalarDilation` to compute $J(\widehat{f_s})$ as the inverse dilation applied to $J(\widehat f)$ times the Haar modulus of multiplication by $s$ on $F$ raised to $\dim_F V$. This scalar is nonzero. `hat_surjective` uses Fourier inversion for the self-dual bicharacter attached to $B$. The square is reflection times the positive Fourier constant of the chosen measure. Reflection preserves the subspace by dilation at $-1$, so dividing by the constant gives a preimage.

For `approximate` one further assumes zero-dimensional topology on $V$, finite-dimensionality of the germ space and `EllipticDensity` for `transform`. The last hypothesis includes the density formula on the specified elliptic set with its specified integration measure, which can be chosen independently of the Fourier measure. Every germ has the form $J(\widehat f)$. A unit of norm less than one has powers tending to zero, so the computed injective operator and `EllipticDensity.approximate` give the same germ from a test supported in the elliptic part of any neighborhood of zero. The density formula, finite-dimensionality and the stability hypotheses for the chosen cuspidal and germ spaces are inputs.
