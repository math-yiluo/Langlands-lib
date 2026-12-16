# The continuous dual of real twisted elliptic cohomology

`realEllipticFourier` proves [the continuous character classification](RealEllipticFourierStatement.md). Write $D=\{\pm1\}^{m+1}$ and let $c$ be the comparison map from $D\times (S^1)^m$ to the twisted cohomology group $H^1$. Every continuous character $\chi$ of $H^1$ has a unique pair of parameters $s\in D$ and $n\in\mathbb Z^m$ satisfying
$$
  \chi(c(z,u))=\underbrace{\prod_{j\,\colon s_j=-1}z_j}_{B(s,z)}\prod_{i=1}^m u_i^{n_i}.
$$
The assignment $(s,n)\mapsto\chi$ is the unique group isomorphism satisfying this formula.

## Recovering the parameters

`EllipticCohomology.wave_bijective` first classifies continuous characters on the coordinate group. The character `wave` is the right side of the formula. Its restriction to $D$ is $B(s,-)$ by `wave_sign`. On the $i$-th circle it is $w\mapsto w^{n_i}$ by `wave_single`, since every other factor is one.

The bijection [`signLabel_bijective`](RealEllipticLabelProof.md) recovers $s$ from the first restriction. To distinguish weights $a\ne b$ on one circle, take $w=\exp(\pi\mathrm{i}/(a-b))$. Then $w^{a-b}=\exp(\pi\mathrm{i})\ne1$, so $w^a\ne w^b$. This proves injectivity.

Conversely, restrict any continuous character of the coordinate group to $D$ to get its label, and to each circle by inserting $w$ in position $i$ with all other entries one. This insertion is continuous by `continuous_mulSingle`. The restricted character takes values in $\mathbb C^\times$, so the underlying complex function never vanishes. Hence [`exists_zpow_of_continuous_circle_mul`](../../HarmonicAnalysis/ArchimedeanCharacterParameters.md) gives an integer exponent $n_i$. The resulting wave agrees with the character on the full circle product by `MonoidHom.pi_ext`, since each tuple is the product of its single-coordinate factors. Multiplying the sign and circle parts gives agreement everywhere. When $m=0$, the circle product is trivial and only the sign remains.

## Passing to the quotient

By [`realEllipticCohomology`](RealEllipticCohomologyProof.md), $c$ is bijective. The homomorphism `fourier` uses the inverse of the topological group isomorphism `coordinates` obtained from this result. By `fourier_comparison`, pulling each of its values back along $c$ gives the corresponding wave. Thus injectivity follows from injectivity of `wave`. For surjectivity, pull $\chi$ back along the continuous map $c$, find its wave, and use surjectivity of $c$ to obtain equality on $H^1$. `MulEquiv.ofBijective` now gives the isomorphism. Any other isomorphism satisfying the formula agrees on every $c(z,u)$ for every frequency, hence agrees everywhere.

This calculation concerns the geometric group in the setting of Kaletha, §5.2, (5.2.1), p. 38 (`kaletha-disconnected-2210-02519-v2`), with the real endoscopic application of AGIKMS, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). Identifying the characters with Weil group classes and normalizing the arithmetic pairing are separate questions.
