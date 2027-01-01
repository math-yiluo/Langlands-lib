# Geometric invariance of the twisted discriminant

`DiscriminantStatement` asserts equality of the moving determinants of geometrically twisted conjugate rational points. Over a nonarchimedean local field this gives invariance of `Transfer.deltaIV` under geometric twisted conjugacy on both sides and translation on the auxiliary side by a rational point of the central kernel.

## Determinant over the ground field

Let $G$ be an affine group scheme locally of finite type over a field $F$, and $\alpha$ an automorphism. For $p\in G(F)$ put $a_p=d(\operatorname{Int}(p)\circ\alpha)$. The [moving determinant](../SimultaneousTransfer/AlgebraicOrbit.md) is the determinant of $1-a_p$ on $\operatorname{Lie}(G)/\ker(1-a_p)$. The first assertion compares these elements of $F$ when $q=xp\alpha(x)^{-1}$ for $x\in G(\overline F)$. It requires neither regularity nor a choice of rational conjugator.

## Auxiliary group

Write $E$ for an [auxiliary extension](../SimultaneousTransfer/Auxiliary.md) with projection $J\to H$, central kernel $C$ and compatible automorphisms $\varphi,\theta$. Take $G,H$ affine and locally of finite type. For regular points $\delta,\epsilon$ upstairs and $p,q$ on the source, suppose $\epsilon$ is geometrically $\varphi$-conjugate to $c\delta$ with $c\in C(F)$, and $q$ geometrically $\alpha$-conjugate to $p$. Then [the quotient of square roots](../Transfer/Matching.md) has the same value at $(\delta,p)$ and $(\epsilon,q)$. Its denominator uses the projection to $H$, where $c$ disappears.

This isolates the discriminant calculation in the transformation laws for twisted factors. KS §4.5 takes the source quotient by the Lie algebra of the centralizer of the neutral fixed group and uses the opposite sign. The latter change leaves the absolute value unchanged. With norm data $N$, [Fourth](Fourth.md) identifies the additional contribution from the moving toral directions in `Transfer.deltaIV` as $|N.\mathrm{det}|_F^{1/2}$. The determinant comparison before taking absolute values and the formulation with compatible twists on the auxiliary groups are algebraic extensions of this calculation.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.5 p. 46 for the discriminants and §5.1 pp. 51–52, 55 for the transformation laws of the full factors.
