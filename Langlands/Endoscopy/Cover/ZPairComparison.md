# The prime comparison for a z-pair in splitting coordinates

`ZPairComparisonStatement` gives the ordinary splitting form of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 4.5.1 and Remark 4.5.2, pp. 65–68. It concerns quasi-split nonarchimedean transfer data in characteristic zero, with the inverse datum for the prime convention. The data supply a pinned Weil section in the endoscopic extension. A matrix realization of the dual maps of a $z$-extension $H_1\to H$ is assumed, with closed target dual group, the prescribed Galois action on its centre and compatibility of the two sections on the included dual group. Fix a $z$-pair homomorphism $\xi$ for that realization.

The statement gives the exact sequence $P$ on rational points with kernel $Z_1(F)$ and a continuous section $s(w)=(s_H(w),w)$ in the group of the original datum. If $s_1$ denotes the target section, there is a unique ordinary central cocycle $z$ such that
$$
 \xi(s(w))=z(w)^{-1}s_1(w).
$$
Here and below central elements are understood in the indicated matrix realizations. For any twisted section presentation $s=u e$ with parameter cochain $u$, the cochain $u_1=\widehat p(u)z$ satisfies $\xi(e(w))=u_1(w)^{-1}s_1(w)$. Its restriction to the dual of the kernel torus is the inverse of `ξ.parameter`. This accounts for the inverse of the cochain $r_1$ in the calculation on p. 67.

There is a unique ordinary character $\nu$ of $H_1(F)$ paired with $z$ through `CentralPairing.ViaTorus`. On $Z_1(F)$ its restriction is the inverse of `ξ.lambdaH pair .prime` and equals `ξ.lambdaH pair .renormalized`. Write $\lambda_1$ for the prime character. For a double extension $C$ of $H(F)$ with a genuine character $\psi$, put
$$
 \mu_1(y,b)=\psi(y)\nu(b),\qquad C(y)=p(b).
$$
This character restricts to the sign and to $\lambda_1^{-1}$ on the two kernels. For every scalar $\epsilon$, `IsPrimeDescent` gives
$$
 \epsilon\,\operatorname{classicalZPrime}(b,\delta)
 =\operatorname{coverPrime}(C,\psi,\operatorname{classicalPrime},\epsilon)(y,\delta)\,\mu_1(y,b).
$$
The left side uses the four-term calculation with the corrected third parameter. The equality holds for every lift, so the right side descends to $H_1(F)$. Both sides have central law $\lambda_1^{-1}$. The cover function is both genuine and anti-genuine for the sign, and is the unique function giving this equality with $\mu_1$. The scalar permits the pinned case $1$ and a common Whittaker multiplier.

The splitting formula for `coverPrime` uses $\psi$ as input. Identifying that function with the root formula on a particular cover requires the group parameter and torus compatibility hypotheses of `StableComparisonStatement`. The cochain assertion here does not assert a correspondence for arbitrary $C$ and $\psi$.
