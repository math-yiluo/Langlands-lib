# Weighted rows of the signed tensor chart after dilation

`SignedTransferRowsStatement` concerns the tensor test in `SignedCalibrationStatement`. Take a finite extension $E/F$ of nonarchimedean local fields with the norm and topology hypotheses in the declaration, in characteristic zero. For an involutive $F$-automorphism $\sigma$ of $E$ let $G=\mathrm{GL}_{n+1}(E)$, $\theta$ the signed twist, $H$ its fixed group `groupOf`, and $X$ the skew matrices `signedFixed`. The action of $H$ on $X$ is continuous and given by conjugation. Write $\iota$ and $i$ for the inclusions. Use a regular Haar measure on $G$ and a two-sided Haar measure on $H$.

Assume an exponential chart $e$ at zero into the fiber domain, the tensor formula `TwistedFibers` for $P$ and a first test $u$ of integral one. Its fiber factor is

$$\delta=|2|_F^{\dim_F(X_1\times X_2)},$$

where $X_1,X_2$ are the moving upper and lower spaces of `SignedSplittingStatement`, and absolute values denote Haar moduli. There is an open neighborhood $U$ of zero in the chart source with the following property. Let $T$ be normalized twisted transfer data with representatives forming a class system for $N$. Require a separable annihilator over $F$ for each $i(v)$ with $v\in U$ satisfying $N(\gamma,\iota(e(v)))$ for some $\gamma$. Write $\dim_F X=d+r$, take $s\ne 0$ complex and $t_l\in F^\times$ tending to zero.

There are measured rows $R_{l,\gamma}$ on $X$ at every scale. Their indices inject into the representative indices with image precisely the classes meeting $\iota(e(U))$. Each term at $x$ has $t_l^2 x\in U$ and $\iota(e(t_l^2 x))$ twisted conjugate to the associated representative $y$. Its weight is

$$\frac{T.\mathrm{factor}(\gamma,y)}{\delta\, s\, |t_l|_F^d}.$$

For $t_l^2 v\in U$, the norm condition at $\iota(e(t_l^2 v))$ holds exactly when $v$ belongs to a unique term orbit. For each Schwartz–Bruhat test $\varphi$ and all sufficiently large $l$, simultaneously for every $\gamma$, the full twisted sum for `tensorLift e P u (regularDilation d (t l) φ)` is

$$s\,|t_l|_F^{-2r}\,R_{l,\gamma}(\varphi).$$

This is the twisted side of the codimension comparison in `PrincipalRowsStatement`. The scale $s$ can absorb a nonzero transfer constant. The construction specializes `FiberClassRowsStatement` by `SignedTraceStatement` and transports each measured term through inverse square dilation. It leaves the comparison with the intermediate Lie transfer and the verification of the norm and factor formulas separate.
