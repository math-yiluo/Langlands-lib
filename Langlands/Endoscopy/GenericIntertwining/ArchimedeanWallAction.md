# Passing equivariance to a limit of intertwining operators

The fixed smooth pictures in `ArchimedeanPicture` compare intertwining
operators at different twists. To recover equivariance of a limiting operator
one also needs the action of an arbitrary group element in these pictures.
This module derives the required continuity from the flat transport formula
and the continuous bilinear multiplication `ParabolicPair.compactMul` on
compact picture $L^2$ spaces.

Fix a parabolic $P$, inducing representation $\sigma$ and base exponent $x$.
`pictureAction σ x ν g` transports a smooth section to exponent $\nu$,
translates by $g$, and transports back to $x$. Its restriction to the maximal
compact subgroup is
$$
 k\longmapsto \exp\big((x-\nu)(H_P(g^{-1}k))\big)\,F(g^{-1}k).
$$
Indeed the outer transport disappears on the compact subgroup. The inner
transport gives precisely the displayed exponential, with the sign fixed by
`flatTransport_apply`.

For fixed $g$ the function $k\mapsto\eta(H_P(g^{-1}k))$ depends continuously
and linearly on $\eta$ by finite dimensionality. Exponentiation in the Banach
algebra of continuous functions on the maximal compact subgroup is continuous
and agrees with pointwise exponentiation by evaluation. In the ambient $L^2$
space the displayed formula therefore consists of the fixed bounded action at
$x$ followed by multiplication by a continuously varying function.
`tendsto_pictureAction` deduces joint convergence when $\nu\to x$ and the
sections converge in the Hilbert picture. The exponents may be complex, and
the proof requires no unitarity hypothesis.

`inPicture_action` transports the intertwining identity. Suppose on a
nontrivial filter both exponents converge to their base values and the
transported operators have a linear limit on all converging families of
smooth inputs with smooth limit, with convergence measured in the two
Hilbert pictures. `intertwines_of_picture_limit` applies the joint convergence
lemma to a translated fixed input on one side and to its varying image on
the other. Uniqueness of the Hilbert limit and injectivity on smooth sections
give equivariance of the limiting linear map.
