# Spherical tests on twisted spaces

`Langlands.Endoscopy.Transfer.Spherical.SphericalTestsStatement` isolates the test functions appearing in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.6.4, p. 165. The field is nonarchimedean local of characteristic zero. Choose the chart origins in the compact open twisted cosets, so these cosets are represented by compact open subgroups $K\subset G(F)$ and $L\subset J(F)$, each stable under the respective automorphism. We use the ordinary unital convolution algebras `HeckeAlgebra.Corner` of [Corner](../../Representation/Hecke/Corner.md) for these two subgroups. The test spaces are those of [Matching](Matching.md).

## Source tests

`SourceLevel` uses the Haar measure of `Source`, assumed also right invariant, with $K$ of mass one and $\omega|_K=1$. `SourceLevel.test` forgets bi-invariance. The first part identifies the unit with $1_K$ and the image of $h$ with the left convolution

$$
 (h*1_K)(y)=\int_{G(F)} h(x)1_K(x^{-1}y)\,dx=h(y).
$$

It also asserts existence and uniqueness of a complex linear map $R$ to the Schwartz–Bruhat space specified by `SourceLevel.RightAction`. With $\alpha$ the twist in the rational chart, the stated formula is

$$
 R(h)(y)=(1_K*(\omega^{-1}h))(y)
 =\int_{G(F)}1_K(y\alpha(x)^{-1})\omega(x)^{-1}h(x)\,dx
 =\omega(\alpha^{-1}(y))^{-1}h(\alpha^{-1}(y)).
$$

In particular $R(1)=1_K$. The inverse character in this convolution is part of the spherical formula. The raw orbital integral itself uses the positive power of the character.

## Auxiliary unit and tests

`AuxiliaryLevel` uses a separate Haar measure on $J(F)$, also right invariant, with $L$ of mass one. The auxiliary group is the extension $C\xrightarrow{i} J\to H$. The twist $\varphi$ fixes the image of $C(F)$ and the central character $\chi$ is trivial on $i^{-1}(L)$. `AuxiliaryLevel.IsUnit` specifies the unique auxiliary test $u$ that is one on $L$ and vanishes off $i(C(F))L$. The central law already built into the test space gives $u(i(c)z)=\chi(c)^{-1}$ for $z\in L$. Thus the image of the support downstairs is compact even for a noncompact kernel.

`Actions` packages $u$ and the complex linear maps on the spherical algebra upstairs

$$
 \begin{aligned}
  A_l(k)(y)&=\int_{J(F)} k(x)u(x^{-1}y)\,dx,\\
  A_r(k)(y)&=\int_{J(F)} u(y\varphi(x)^{-1})k(x)\,dx.
 \end{aligned}
$$

The statement asserts existence and uniqueness of this package with both maps taking values in the auxiliary test space, $A_l(1)=A_r(1)=u$, and $A_l(k)=A_r(k)$ whenever $k\circ\varphi=k$. The compact open hypotheses suffice for these identities. In I.6.4 the levels are hyperspecial and a further relation on the Satake transforms singles out the pairs of spherical functions used for transfer. No fundamental lemma or matching conclusion enters the present statement.
