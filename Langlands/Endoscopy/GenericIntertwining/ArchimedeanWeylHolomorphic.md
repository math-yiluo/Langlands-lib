# Holomorphy of the unnormalized integral in its convergence region

Consider the unnormalized integral of AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25, in the inverse-argument convention of `ArchimedeanIntegral`. Fix a unitary Hilbert inducing representation $\sigma$ and a Weyl lift $w$ from $P$ to $Q$. Suppose that on an open set $U$ of complex split parameters the scalar weight is integrable for the Borel measure $\mu$ on the quotient, and that $J(\nu)$ realizes the integral there. The family can take arbitrary operator values outside $U$.

For any fixed source and target parameters $x,y$, write $J_{x,y}(\nu)$ for `inPicture x y (J ν)`, obtained by flat transport on each side. For every smooth section $F$ at $x$, `analyticOnNhd_compactRestriction` gives holomorphy on $U$ of

$$
\nu\longmapsto \ell\left((J_{x,y}(\nu)F)|_K\right)
$$

for every continuous complex linear functional $\ell$ on $C(K,\mathcal H_\sigma)$ with its supremum norm. `analyticOnNhd_embed` gives the same conclusion for the image in the induced Hilbert space at $y$ and any continuous linear functional on that space. Neither result imposes a finiteness condition under $K$ on $F$.

One can take the open set given by `exists_integrable_weight` in `ArchimedeanWeylConvergence` under its hypotheses. Indeed `isOpen_positiveConeTranslate` follows by continuity of evaluation at the unique trace dual of each of the finitely many positive roots. `nonempty_positiveConeTranslate` uses large positive multiples of the trace pairing with the regular element. Its value on the dual of each positive root is strictly positive before scaling.

## Proof by integration in the compact picture

`compactKernel` collects the integrand at every $k\in K$ into one continuous function. At a quotient point $z$ represented by $u$ the function is $k\mapsto F(ku^{-1}w)$. It varies continuously in $z$. Applying the scalar weight estimate to the translates by $k^{-1}$ bounds its supremum norm by the weight times $\|F|_K\|_\infty$. This proves Bochner integrability whenever the weight is integrable. Evaluation commutes with the integral, so `Realizes` and the invariance of compact restrictions under flat transport identify the result with the required restriction.

The height $H_P(ku^{-1}w)=H_P(u^{-1}w)$ is independent of $k$. Thus flat transport from $x$ to $\nu$ multiplies the whole kernel at $z$ by $\exp((x-\nu)(H_P(u^{-1}w)))$. After applying $\ell$ and choosing complex coordinates, the integrand is a constant times the exponential of a complex linear form. It is entire and its absolute value is real convex. The integral theorem in `ConvexIntegralDomain` therefore gives complex differentiability on the interior of the domain of absolute convergence, which contains the coordinate image of $U$. `DifferentiableAnalytic` gives analyticity there. Pulling back along the coordinate map and commuting $\ell$ with the integral proves the first assertion.

Finally extend a functional on the induced Hilbert space to the ambient $L^2(K,\mathcal H_\sigma)$ by Hahn–Banach and compose it with the continuous map from continuous functions to $L^2$. The preceding assertion then gives the Hilbert space test.
