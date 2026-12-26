# Real height limits of induced centralizer families

`LogGerms.CentralizerLimitStatement` isolates the height limit in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.7, pp. 202–203, (9)–(11), in the centralizer setting of II.1.9, pp. 209–210, (3) and the ensuing product, and V.6.2, p. 567, (3). The signed volume calculation of II.3.2, pp. 281–282, gives a way to take this limit after evaluating the family at spectral zero.

Let $R$ be an ambient root set and $L$ a Levi subspace contained in $a$. Let $T$ be a finite set of centralizer roots. Every nonzero restriction to $a$ of a member of $T$ must be a positive rational multiple of a restriction of an ambient root. For each $\delta\in T$, the coefficient $\rho(\delta)$ lies on the real line spanned by $\delta$. This includes the collinear pole vectors before summation over fibres in II.1.9(3).

For $X\in a$, induce `centralizerProduct` from $a$ to $L$ using `GMFamily.inducedFamily`. For each chamber $P$ of $R$ at $L$, `fineHeightProduct` writes the result as a product over the individual members of `centralizerPositive L T P`. Its factor for $\delta$ is

$$
\exp\left(\tfrac i2\Lambda(\rho(\delta)|_L)
\log|\exp(t)-\exp(-t)|\right),\qquad t=\langle\delta|_a,X\rangle .
$$

Here restriction denotes orthogonal projection. Only the spectral vector is projected to $L$. Roots vanishing on $L$ contribute one since the extended parameter kills their coefficients. The identity holds on all of $a$ with Lean's convention $\log 0=0$.

Take $Y\in L$ regular for the **nonzero** restrictions of $T$ to $L$, and write $z$ for its image in $a$. At $X=z$ the product equals `centralizerProduct` formed directly on $L$ at $Y$. The statement gives both equality and convergence as $X\to z$ for each chamber and each spectral parameter, and also for `familyZeroValue`. This last value uses `limUnder` of the regular spectral sum. Its height limit can be obtained from a finite signed volume formula, without interchanging the two limits. No separate spectral convergence assertion is included. `CentralizerDescentStatement` treats the further comparison of projected coefficients with those for an induced orbit representative.
