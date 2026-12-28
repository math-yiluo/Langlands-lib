# The correction coefficient on the induction interval

`InductionCorrectionLaws` gives the coefficient specialization in Mœglin–Waldspurger, volume 1, II.1.7(9), pp. 202–203, for the determinant sum on p. 199. It uses the modified family of II.1.5 and the projected induction formula of II.1.4(4).

Use `InductionInterval` with split components ordered by inclusion. Let $a$ be the source component and $b$ that of the inducing Levi. The interval realizes all the Levi flats of a root set $R$ inside $a$. Fix a source point $p$, a point $q$ of the inducing Levi, and a bijection $e$ between indices below $m$ and the indices of the perturbation at $q$.

Assume a common root realization as in `CorrectionSpecializationStatement`. The centralizer roots $T$ have vectors $\rho(\beta)$ along their root lines, and their nonzero projections to $a$ occur among the projected ambient roots. The coefficients $\tau$ on the distinct nonzero projections to a centralizer space $c\supseteq b$ are the corresponding sums of projected vectors. At a parameter $t$ off the root walls of $b$, the characters restricting nontrivially from $a$ agree at $z$ with their restrictions at $t$. Write $f_x,g_t$ for the correction products formed on $a,b$ using these data. The chart hypotheses identify `rootCoeff` near $z$ along the source directions with the Levi coefficients of $f_x$, and the coefficients at $q,t$ with those of $g_t$ via $e$.

For all $x$ sufficiently close to $z$ along the source directions, simultaneously for all $r\le m$,

$$\sum_k d(r,\top,m,k)\,\mathrm{rootCoeff}(p,k,x)
= \mathrm{coeff}_{q,t}(e(r)).$$

The sum uses the interval's incidence convention with zero terms outside the interval. Each `outerCoeff` therefore tends to the indicated value. This proves the coefficient part of `InductionInterval.Specializes` for such charts. The common realization, the availability of the parameters and the comparison of orbital evaluations on one test are separate geometric inputs.
