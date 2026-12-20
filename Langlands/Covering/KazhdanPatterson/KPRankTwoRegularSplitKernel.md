# Regular split terms of the ordinary truncated kernel

Use the determinant-norm-one group $N$ for $\mathrm{GL}_2$ over a number field $F$, its rational subgroup $\Delta$ and its diagonal subgroup $Z$. Let $u$ be a continuous compactly supported complex test on $N$, with compatible measures $\nu_\Delta,\nu_Z,\nu_Q$ on the rational, diagonal and rational-in-diagonal quotients as in `KPRankTwoSplitAffineOrbit`. Put $d=\mathrm{splitDegreeFactor}(\nu_Q)$, and let $C_b(R)$ and $w_b$ be the translated canonical cutoff and the corresponding weight on $Z\backslash N$.

For each ordered pair $s$ of distinct elements of $F^\times$ write $f_s(Zg)=u(g^{-1}\operatorname{diag}(s)g)$. The ordinary and weighted integrals `splitOrbitIntegral` and `weightedSplitOrbitIntegral` are

$$
 I_0(s)=\int f_s\,d\nu_Z,\qquad I_1(s)=\int w_b f_s\,d\nu_Z.
$$

Write $B_b(R)$ for `outsideSplitIntegral` on $C_b(R)$, the sum of the truncated class integrals for all contributing rational classes outside the image of `splitPairClass`. In particular it retains the singular terms. The theorem `integral_kernel_regularSplit` states that for all sufficiently large $R$ the ordinary diagonal kernel satisfies

$$
 \int_{C_b(R)}K_u(p,p)\,d\nu_\Delta(p)
   = B_b(R)+\frac{d}{2}\left(2R\sum_s I_0(s)-\sum_s I_1(s)\right).
$$

`ordinaryClasses` is finite by the adelic projection criterion of `KPRankTwoRationalClassKernel`, applied to the inclusion of $N$. Its inverse image on ordered regular pairs is also finite, and both orbital integrals vanish off this set by `splitOrbitIntegral_support`. The proof groups the truncated kernel by rational classes and uses `sum_splitPairsOver` to count each regular split class with its two orderings. The coset formula `splitClassKernel_eq_series` makes the one-class identity `integral_splitOrbitSeries` applicable. Intersecting the finitely many eventual conditions gives a common threshold, and the two sums separate by linearity.
