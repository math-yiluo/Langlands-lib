# Cancellation of the elliptic power index in normalized torus integrals

`kpEllipticIntegralTransfer` proves `KPEllipticIntegralTransferStatement`. Let $G=\mathrm{GL}_r(F)$ for $r>0$ over a characteristic-zero nonarchimedean local field containing a primitive $n$th root of unity, $n>0$. Use the locally split Steinberg cover for either Hilbert sign with the specified defect character and determinant twist parameter $c$. Write $p$ for its projection and $C$ for the character lift constant. Let $T$ be an elliptic Weyl torus, $L=p^{-1}(T)$, and $W,Z$ the intersections of $T,L$ with the respective ambient centers.

Equip $T/W$ and $L/Z$ with arbitrary Borel Haar measures $\mu,\nu$. Let $a,b$ be complex functions on these quotients. Assume $b$ is integrable and $b(yZ)\ne 0$ implies that $y$ is good and $p(y)$ is regular semisimple. Suppose that for each $t\in T$ with $t^n$ regular semisimple there exists $y\in L$ with
$$
p(y)=t^n,\qquad b(yZ)=(n/C)^2a(tW).
$$
Then the normalized integrals agree,
$$
\frac{1}{\mu(T/W)}\int_{T/W} a\,d\mu = \frac{1}{\nu(L/Z)}\int_{L/Z} b\,d\nu.
$$

## Derivation

Compact scalar representatives give compactness of the first quotient. The lifted compact window gives compactness of the second, which is Hausdorff by closedness of the center and second countable by the local splitting. The map $\varphi$ of `kpEllipticPowerMap` has finite image index $i=(n/C)^2$ and the support hypothesis makes $b$ vanish outside the image. Thus `kpPowerImageIntegral` identifies the normalized integral of $b\circ\varphi$ with $i$ times the normalized integral of $b$. By `kpTorusRegularPowerAE`, almost every class has a representative to which the assumed identity applies. Hence $b\circ\varphi=ia$ almost everywhere. Pull the constant out of the integral and cancel the nonzero index.
