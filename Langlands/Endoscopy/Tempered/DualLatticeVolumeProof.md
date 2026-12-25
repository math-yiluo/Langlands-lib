# Proof of the dual lattice volume formula

`Langlands.Endoscopy.Tempered.dualLatticeVolume` proves
`DualLatticeVolumeStatement`. The computation is a step in the Haar
normalization for [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

`DualLatticeVolume.fourierConstant` applies Fourier inversion at zero to
the indicator of $L$. Its Fourier transform is $\mu(L)$ times the
indicator of the annihilator $A$, which is open by compactness of $L$.
The second transform at zero is therefore $\mu(L)\mu(A)$. This is the
indicator calculation used in `Langlands.Theta.WeilIndex.Defs`, here for
any self-dual bicharacter with the stated topological assumptions.

Apply this calculation to $\psi\circ\beta$. The determinant hypothesis
implies that $\alpha$ is nondegenerate. Compose the map to the dual
for the flipped form of $\alpha$ with the inverse duality map for
$\beta$. Symmetry of $\beta$ gives $\beta(z,Ty)=\alpha(z,y)$ for this
linear equivalence $T$. Taking determinants in a common basis gives
$\det T=D$ after cancelling $\det\beta$. The right annihilator for
$\alpha$ is $T^{-1}A$. Its measure is $|D|_F^{-1}\mu(A)$ by the additive
Haar scaling formula and the identification of the field modulus with
the residue-normalized absolute value. Substitution gives the result.
