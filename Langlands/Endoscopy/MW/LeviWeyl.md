# Rational transport between Levi spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.1, pp. 54–55, definition before (8)
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use the rational transporter modulo the source Levi. This module defines
the rational side of that comparison.

For two [Levi spaces](Parabolic.md) $A=\widetilde M$ and
$B=\widetilde M'$ in a rational chart with twist $\theta$, `Transports`
tests whether $g\in G(F)$ conjugates $A$ to $B$. It tests membership in
both directions after every base change. We use **left** conjugation
$x\mapsto gx\theta(g)^{-1}$ in the chart, so the action on rational
points corresponds to using $g^{-1}$ in the right conjugation convention
of [TwistedSpace](../TwistedSpace.md).

`A.weyl B` consists of the subsets $gM(F)$ for all such $g$. In particular,
$W(A,A)$ uses the normalizer of the twisted space. Transport of the
ordinary Levi alone need not preserve its translate. `LeviWeylStatement`
gives the additional test that the chosen origin lands in the target
space. It also asserts equality of cosets exactly when the representatives
differ on the right by an element of $M(F)$, invariance of the transporter
condition under that change, and finiteness of $W(A,B)$.

For $g$ carrying $A$ to $B$ and $h$ carrying $B$ to $C$, composition is
ordinary multiplication of subsets,
$$
  (hM'(F))(gM(F))=hgM(F).
$$
The statement specifies the identities $M(F)$ and $M'(F)$, inversion of
cosets, and the identity and inverse laws. Associativity is that of set
multiplication. Finiteness can be seen by following the image of a fixed
source parabolic among the [parabolics with Levi $M'$](../../GroupScheme/Rational/LeviSplitComponentRecallStatements.md).
