# Varying the splitting cocycle

This module carries out Langlands and Shelstad, *On the definition of
transfer factors* (1987), (2.3.2), with the product convention of
`splittingTorusPart`. Fix the conjugating isomorphism of a given splitting
cocycle. `Transport.negative_iff` uses equivariance of pullback and
injectivity of the transported root map to identify the second sign test
with negativity of $\sigma^{-1}x$ in the transported gauge. `Transport.part`
turns the conditional finite product over pinned indices into a product
over the corresponding ambient roots.

Write $y_x$ for the lifted coroot. The ratio $b_x=a'_x/a_x$ is even and
Galois equivariant. Multiplicativity of evaluation gives `Transport.part_change`,
$$
  X_{a'}(\sigma)=z_b(\sigma)X_a(\sigma),\qquad
  z_b(\sigma)=\prod_{x>0,\ \sigma^{-1}x<0} y_x(b_x),
$$
where $X$ denotes the torus part. The proof uses only the restrictions of
the two transported sets of $a$-data to actual roots.

`ADataChange.value` assumes the geometric comparison `ScRootPullbackStatement`
and a root datum with the criterion for $R_H$ given by $s_T$. It keeps the
original conjugator, Weyl elements, Tits representatives and torus witnesses.
The new cocycle is the product of the old cocycle and $z_b$. Commuting the
factors in the torus before applying its inclusion puts $z_b$ on the left
of the ambient group expression. This proves the new splitting identity.
The original fixed dual point can be reused. Multiplicativity of its pairing
and `ADataChange.pairing` give the new value. The second input value supplies
transported $a$-data, and its numerical value plays no role.
