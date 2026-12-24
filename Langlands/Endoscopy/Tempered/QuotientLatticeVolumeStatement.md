# Haar normalization from a self-dual quotient lattice

`Langlands.Endoscopy.Tempered.QuotientLatticeVolumeStatement` is a
derived measure comparison for [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It relates the two Haar measures used in a
quotient volume to their Fourier inversion constants. The intended
$C$ parametrizes a Lie centralizer and $\omega$ is the orbit pairing.

Let $Y,B$ be finite dimensional over a nonarchimedean local field $F$,
with module topologies, Borel sets and additive Haar measures $\mu,\nu$.
Fix a nontrivial continuous unitary additive character $\psi$ of $F$.
Take symmetric nondegenerate bilinear forms $\beta$ on $Y$ and $\gamma$
on $B$, and linear maps $C:B\to Y$, $R:Y\to B$ with $RC=1$. Let
$\omega$ be bilinear on $Y$ with $\omega(Cb,y)=0$ for all $b,y$.
Assume that in a common basis of $Y$ the Gram determinants satisfy
$$
 \det\big((z,y)\mapsto\gamma(Rz,Ry)+\omega(z,y)\big)
   =D\det\beta,\qquad D\ne0.
$$
For a compact open additive subgroup $L\subseteq Y$ assume precisely
$$
 \{y\mid \forall z\in L,\ \psi(\omega(z,y))=1\}=L+C(B).
$$
Write $c_\beta(\mu)$ and $c_\gamma(\nu)$ for the Fourier inversion
constants of the respective forms composed with $\psi$. Then
$$
 c_\beta(\mu)\nu(C^{-1}L)^2=|D|_F\,\mu(L)^2c_\gamma(\nu),
$$
with the residue-normalized absolute value. The identity applies to a
lattice with arbitrary fibers over its projection to $Y/C(B)$, subject
to the displayed annihilator condition.
