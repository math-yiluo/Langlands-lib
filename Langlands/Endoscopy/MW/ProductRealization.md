# Rational realization of the Levi of a product datum

This is a derived form of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3, p. 60, (1) and the following
paragraph. It connects the matrix product with the rational Levi and the
pinned models used to define transfer factors.

## The defining cocharacter

`DualSubgroup.DefiningCocharacter M i` means that the image of the
algebraic matrix cocharacter $i$ belongs to the joint center of the
smaller twisted matrix group and cuts out $\widehat M$ by centralization
in $\widehat G$. Thus it commutes with all matrix entries of the smaller
extension and with the twist. The cocharacter can have a kernel. Even the
trivial cocharacter is allowed when $\widehat M=\widehat G$.

`ProductRealizationStatement` first asserts that this hypothesis implies
`M.IsJointLevi`, the equality obtained by using the entire identity
component of the joint center in place of the cocharacter image.

## The product

Let $D$ be the smaller datum and $E$ an ambient datum whose parameter
differs from that of $D$ by an element of $Z(\widehat M)$ and whose
extension is the product of the connected dual centralizer with the
extension of $D$. These are the conditions on the output of the product
construction, including its fixed central translates. Assume that the
ambient dual is algebraic with no nontrivial normal unipotent subgroup.
Use a continuous dense Weil projection to the absolute Galois group of a
characteristic-zero field with `FiniteWeilDescent`.

The statement places the image of $i$ in $\widehat M'$ and gives
$\widehat M'=\widehat G'\cap\widehat M$. Moreover the extension of $D$
equals both the intersection of the extension of $E$ with that of $M$
and the full centralizer of $i$ in the extension of $E$. Connectedness
of the kernel of this centralizer is the key step from a component to
the whole intersection. The splitting of $D$ allows the equality to pass
to extensions.

`RealizesLeviInclusion` records the rational realization of this pair.
It gives a quasi-split group and a quasi-split rational Levi with rational
splittings. The Levi lies in the untwisted group with origin one. There
are fixed dominant dual and original cocharacters with the same vanishing
roots. The former has matrix image $i$ and cuts out the dual Levi, and
the latter determines the parabolic. The representation realizing $E$
restricts to the representation realizing $D$, both with the pinned
models of `MatrixLevi`. The map on dual torus points is precomposition
by the inverse map on cocharacters of the standard face. The comparison
of twisted spaces requires additional central torsor data.
