# Haar normalization on the stabilizer of a split regular nilpotent

`Langlands.Endoscopy.SplitBC.SplitStabilizerVolumeStatement` supplies the stabilizer volume term of `OrbitPatch`, used to calculate the regular nilpotent contribution in the setting of [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).

Let $G$ be the split symplectic or split odd special orthogonal group of rank $n$ over a nonarchimedean local field $F$ of characteristic zero. Let $Y$ in its Lie algebra be the sum of the negative simple root vectors with nonzero coefficients, and $H$ its stabilizer under conjugation. Give $H$ a Borel measurable structure. Fix an open partial homeomorphism $e$ taking zero to the identity and agreeing on its source with the matrix exponential. Let $L$ be any compact open additive subgroup in the Lie algebra.

There exists a two-sided Haar measure $dh$ on $H$ such that for each sequence of nonzero scalars $t_j\to 0$, eventually

$$
dh\big(H\cap e(t_j L)\big)=|t_j|_F^n.
$$

Here the left side denotes the real measure of the preimage under the inclusion of $H$, cast to the complex numbers. The absolute value on the right is the modulus of scalar multiplication on the additive group of $F$. The measure is chosen before the sequence of scalars.
