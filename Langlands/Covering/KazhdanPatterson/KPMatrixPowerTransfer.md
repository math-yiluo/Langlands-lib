# Weyl-normalized transfer from the cover to the linear group

`kpMatrixPowerTransfer` treats $G=\mathrm{GL}_r(F)$ for $r>0$ over a nonarchimedean local field of characteristic zero. Assume `KPMezoAssumptionOne n r c`, a primitive $n$th root of unity in $F$, and $n\ne 0$ in $F$. For a central cocycle with coefficients in $\mu_n(F)$, a determinant twist with parameter $c$, and local splitting data for the twisted cover, every Schwartz–Bruhat test $\varphi$ on that cover admits a single Schwartz–Bruhat test on $G$ satisfying `KPHeckeIntegralIdentity` at all $x$ with $x^n$ regular semisimple. The lift is `kpTwistedStarMap`. This is a covering-to-linear existence result for arbitrary tests and prescribes no spherical Hecke transform.

The proof is a specialization of `kpCoverPowerTransfer` via `Matrix.toLinAlgEquiv'`. Equivariance of the lifted power follows from `kpTwistedStarMap_conj` and independence of the lift of the conjugating element. For $r\ge 2$, the coprimality condition at $2$ gives odd $n$, hence continuity everywhere by `continuous_kpTwistedStarMap_of_odd`. In rank one every characteristic polynomial has degree one and is separable, so `kpRegularStarContinuity` applies everywhere.

`kpDetDelta` is the positive factor $d(x)=\sqrt{|\det x|_F^{r-1}}$. By `BaseChange.adjointEta_generalLinear_eq`, on the regular semisimple set `kpLieDelta` equals the group Weyl factor times $d(x)$. Given the algebra test $b$ supported on units, `kpMatrixRootTest` uses

$$f(x)=\frac{d(x)}{d(x^n)} b(x).$$

The determinant factors are locally constant by the ultrametric inequality. The embedding of units takes the support of the restriction onto the compact support of $b$. Thus $f$ is a Schwartz–Bruhat test.

`kpMatrixHecke` uses `KPOrbitalMatchVia.commonQuotient` on the quotient by the group centralizer of $x$. Applying the power test identity with the inverse of the section value at each quotient representative identifies its integral with the covering orbital integral. Both determinant factors are constant under conjugation. Pulling their ratio out of the root orbital integral and cancelling $d(x^n)$ gives precisely the Weyl-normalized identity for every regular right-invariant quotient measure.
