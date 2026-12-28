# Descent of the correction product at spectral parameter zero

`CorrectionDescentLaws` gives the coefficient identity used in Mœglin–Waldspurger, volume 1, II.1.7, p. 199, immediately after the introduction of $\varphi(a)$. Take $R$ to be the roots of the ambient intermediate Levi in that identity. Let $a$ be the split component of the source, $b\subseteq a$ the component of the inducing Levi and $z$ the central space of $R$. The subspaces $a,b$ are Levi flats of $R$.

Fix the family $f$ of correction products on $a$ from `Correction`. Assume each coefficient on a nonzero restricted root lies on that root line. The base function $v$ is arbitrary. In the application it comes from a perturbation of the source point. Then

$$\operatorname{familyZeroValue}_{R,b}(\operatorname{inducedFamily}_{R,b,a} f)
=\sum_{L\in\mathcal L_R(a)} d(z,a,b,L)\,\operatorname{leviCorrection}_{R,a,L}(f).$$

Here $L$ runs over the split components of intermediate Levis, `descentD` is the volume factor for the direct sum (zero for a noncomplementary pair), and the correction on the right uses the roots vanishing on $L$. The left side is the coefficient on the inducing Levi obtained by restriction of the spectral parameter to $b$. The formula specializes descent of $(G,M)$-families to the product used in II.1.5, pp. 194–195. It is independent of the choice of a general section of the parabolic chambers.
