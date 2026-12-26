# Compact lifts and central character relations

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.2, p. 957 (the input integral after (1)) and p. 958
(the paragraph immediately after the remark on almost compact tests),
use a compact lift of a test with central character. They describe the
ambiguity of the lift by a span of translation relations. This module
derives the corresponding group assertion for the ordinary local setting.

Let $G$ be a totally disconnected locally compact Hausdorff group and $Z$
a closed central subgroup, with its Borel structure and a fixed Haar
measure $dz$. Let $\omega$ be a smooth unitary character of $Z$. Write
$L_z f(x)=f(z^{-1}x)$ and
$$
P f(x)=\int_Z \omega(z)f(zx)\,dz.
$$
The target `CentralCharacterTest Z ω` transforms by $\omega^{-1}$ and
has compact support modulo $Z$. With this choice of left translation,
`average_leftTranslate` gives $P L_z f=\omega(z)P f$.
`centralRelations` is the complex span of all $L_z f-\omega(z) f$ on
compact locally constant tests. `ker_average` identifies this span with
$\ker P$. In particular this is an algebraic span without any closure.

## Proof of the kernel identity

`exists_centralWindow` starts with the indicator $b$ of the compact open
support of $f$. Divide $b(x)$ by $\int_Z b(z^{-1}x)\,dz$, using zero at
zeros of the denominator. The denominator is locally constant and
$Z$-invariant by central averaging for the trivial character with the
inverse measure. It is positive on the support of $f$ since the set of
contributing $z$ is compact open and contains the identity there. The
resulting compact test $k$ satisfies $\int_Z k(z^{-1}x)\,dz=1$ on this
support.

For any complex linear form $U$ annihilating the span, one has
$U(L_z g)=\omega(z) U(g)$. Consider the joint tests
$$
A(x,z)=f(x)k(z^{-1}x),\qquad B(x,z)=\omega(z)k(x)f(zx).
$$
The multiplication maps $(x,z)\mapsto (x,xz^{\pm 1})$ are closed
embeddings, so these are compactly supported. The slices satisfy
$L_z B(\cdot,z)=\omega(z)A(\cdot,z)$. Hence $U$ has equal values on
the two slices at each $z$. `distribution_zero_of_average_zero` uses
`Distribution.distribution_partialIntegral` to pass this equality to the
integrated tests, which are $f$ and $k\,P f$. Thus every such $U$ kills
$\ker P$. Algebraic dual separation gives the desired inclusion, and the
translation formula gives the converse.

## Descent

`average_surjective` uses `Local.centralProjection`. For any complex
module $V$ and linear map $A$ on compact tests with
$A(L_z f)=\omega(z) A(f)$, `descendCentral` is the induced linear map
on `CentralCharacterTest Z ω`. `descendCentral_average` and
`descendCentral_unique` give its value on every lift and its uniqueness.
Applying this to an averaged output requires proving the stated
translation law for that output. All measure choices here are fixed.
