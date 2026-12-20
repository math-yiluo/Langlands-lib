# Modular character in exponential coordinates

`Langlands.Endoscopy.Tempered.ExponentialModulusStatement` identifies the
modular character of a group element $g$ as
$$
\Delta_G(g)=|\det_F T|_F.
$$
Here $|\cdot|_F$ on units is `distribHaarChar F`. In the `modularCharacter`
convention, conjugation $x\mapsto gxg^{-1}$ multiplies left Haar volumes
by $\Delta_G(g)$.

The field $F$ is a complete ultrametrically normed nonarchimedean local
field of characteristic zero, with nontrivial norm. The group $G$ is
locally compact, Hausdorff and second countable. A faithful multiplicative
map $\rho$ takes values in a finite-dimensional normed $F$-algebra $A$.
The space $Y$ is a finite-dimensional normed $F$-space with its module
topology, and $i:Y\to A$ is a continuous linear embedding. An open partial
homeomorphism $e$ carries zero to the identity, with zero in its source and
$\rho(e(x))=\exp(i(x))$ throughout its source. The linear automorphism
$T$ of $Y$ satisfies $i(Tx)=\rho(g)i(x)\rho(g^{-1})$ for all $x$.

This is a derived change of variables for the study of regular nilpotent
orbital measures in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It permits the use of a nonunimodular subgroup in the
relative invariance hypothesis of `OrbitConvergenceStatement`. The formula
comes from local Haar comparison and linear Haar scaling.
