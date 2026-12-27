# Specialization of the correction family

`CorrectionSpecializationLaws` gives the root product calculation of Mœglin–Waldspurger, volume 1, II.1.7(9)–(11), pp. 202–203, using II.1.4(4) in its projected form. The conventions for the modified family are those of II.1.5, pp. 194–195.

Use a common Euclidean space. Write $a$ for the split component of the source twisted Levi, $b\subseteq a$ for that of the inducing Levi, and $c\supseteq b$ for that of the inducing Levi in the semisimple centralizer. Write $R$ for the ambient root set and $T$ for the centralizer roots before projection. The vectors $\rho(\beta)$ lie on the corresponding root lines. Nonzero restrictions of $T$ to $a$ must occur among the restrictions of $R$. The induced root list $U$ is the set of distinct nonzero projections of $T$ to $c$, viewed in the original Euclidean space. Assume that $\tau$ on $U$ is the sum of the projected $\rho$ vectors in each fiber, the induction input from II.1.4(4).

First put $r=\operatorname{projectedRho}_a(T,\rho)$ and $s=\operatorname{projectedRho}_b(U,\tau)$. For every nonzero $\alpha$ of $b$, the coefficient $s(\alpha)$ is the direct projection sum from $T$ and equals

$$\sum_{\delta\in R|_a,\ \delta|_b=\alpha} \operatorname{pr}_b r(\delta).$$

Next fix split character coordinates $\chi,\psi$ for $a,b$. Take a general parameter $t$ for $b$ and a point $z$ in the torus for $a$ where each character with nonzero restriction agrees with its restricted character at $t$. There is a neighborhood of $z$ on which the following hold simultaneously for every $L\subseteq b$. Write $V$ for the roots of $R$ vanishing on $L$.

* For any positive set $Q$ of a chamber for $V$ on $b$ and any extending chamber $P$ on $a$, the fine correction product at $x$ on $P$ restricted to the spectral parameters of $b$ equals the coarse product at $t$ on $Q$ for every spectral parameter.
* The zero value of the family induced from the fine product for $V$ equals the Levi coefficient `leviCorrection` of the coarse product at $t$ for $L$.

This is an eventual equality of the chamber products and of the zero values defining their coefficients. The identification of the induced family zero value with a sum of descent coefficients is a separate descent calculation. The extension of the root product to a zero base uses the real logarithm convention of `Correction`. Factors above a zero restriction are identically one on the indicated spectral parameters.
