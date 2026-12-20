# The affine contribution of a regular split class

Let $N$ denote the determinant-norm-one subgroup of $\mathrm{GL}_2(\mathbb A_F)$, $\Delta$ its rational subgroup, $Z$ its diagonal subgroup and $\Lambda$ the rational subgroup of $Z$. Write $\nu_\Delta$, $\nu_Z$, $\nu_Q$ for compatible measures on $\Delta\backslash N$, $Z\backslash N$, $\Lambda\backslash Z$ respectively. The conventions use a two-sided Haar measure on $N$, a common right-invariant measure finite on compact sets on $Z$, and counting measures on the rational subgroups.

Fix a rational diagonal $a$ with distinct entries and a continuous compactly supported test $u$ on $N$. The function `splitOrbitTest` is $f(Zg)=u(g^{-1}ag)$. For a right translation $b$ and the rank-one height data of `splitQuotientCutoff`, put $C_b(R)$ equal to that cutoff on $\Delta\backslash N$. Write $w_b$ for `splitOrbitWeight`, the descent of `translatedWeight` to $Z\backslash N$, and $d$ for `splitDegreeFactor` of $\nu_Q$.

The theorem `integral_splitOrbitSeries` gives integrability of the rational class series on $C_b(R)$ and the following identity for all sufficiently large $R$.

$$
 \int_{C_b(R)}\sum_{x\in (\Delta\cap Z)\backslash\Delta} f(Zxg)\,d\nu_\Delta(\Delta g)
 =d\left(2R\int_{Z\backslash N}f\,d\nu_Z
        -\int_{Z\backslash N}w_b f\,d\nu_Z\right).
$$

The cutoff is compact by transport of the canonical height cutoff through the period quotient homeomorphism and right translation. The centralizer of $a$ is $Z$, so `integral_rationalOrbitSeries` unfolds the class onto $(\Delta\cap Z)\backslash N$. By `exists_compact_split_conjugators` the support of $f$ has representatives in a compact subset of $N$. This gives one threshold for `integral_diagonalFibreMap` on all the required representatives. Each corresponding fibre has cutoff mass $d(2R-w_b)$. Applying `integral_cutoffOrbit` integrates this weight against $f$. Both $f$ and $w_b f$ are continuous with compact support, so the integral separates into the two terms displayed above.
