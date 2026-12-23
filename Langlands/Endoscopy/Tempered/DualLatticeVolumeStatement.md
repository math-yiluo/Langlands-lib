# Dual lattice volumes under a change of pairing

`Langlands.Endoscopy.Tempered.DualLatticeVolumeStatement` isolates the
Haar measure calculation needed to compare an ambient symmetric pairing
with one having an alternating block. This is a derived step for the
regular nilpotent comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Let $Y$ be finite dimensional over a nonarchimedean local field $F$, with
the module topology, Borel sets and an additive Haar measure $\mu$. Fix a
nontrivial continuous unitary additive character $\psi$ of $F$. Let
$\beta$ be a symmetric nondegenerate bilinear form and $\alpha$ a
bilinear form such that in a common basis their Gram determinants satisfy
$\det\alpha=D\det\beta$ with $D\ne 0$.

For every compact open additive subgroup $L$ of $Y$, define its right
annihilator by $L^{\perp_\alpha}=\{y\mid \forall z\in L,\ \psi(\alpha(z,y))=1\}$.
Then the Fourier inversion constant `bicharacterFourierConstant` for
$\psi\circ\beta$ is
$$
 |D|_F\,\mu(L)\,\mu(L^{\perp_\alpha}),
$$
where $|\cdot|_F$ is the residue-normalized absolute value. This formula
uses the Jacobian of the change in the second variable and allows
nonsymmetric $\alpha$.
