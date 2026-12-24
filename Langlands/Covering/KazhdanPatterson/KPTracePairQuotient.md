# Product orbital measures for two real blocks

`RealOrbitMeasure x` bundles a nonzero regular measure on the left quotient
of a real general linear group by the centralizer of $x$, invariant under
each right translation. It leaves the normalization free. Such a measure
exists for regular semisimple $x$ by quotient integration. The centralizer
is closed and commutative in this case, so its Haar measure is also right
invariant, as is Haar measure on the general linear group.

For $y$ and $v$ of sizes $k>0$ and $2$, `realPairQuotient y v` identifies
the product of their left quotients with the centralizer quotient of
`realPairLevi k (y,v)` in the Levi. This is the product homeomorphism for
twisted orbits with all three twists equal to the identity. It sends the
cosets of $a,b$ to the coset of `realPairLevi k (a,b)`.

`realPairMeasure` transports the product of the two orbital measures along
this identification. Regularity follows from local finiteness on the
second countable locally compact Hausdorff product and transport by the
homeomorphism. The total mass is nonzero by the product formula on the
whole space. The coset formula intertwines right translation by a Levi
element with the product of right translations by its coordinates, giving
invariance. These constructions supply the Levi measure in real parabolic
integration without a compatibility assumption on Haar normalizations.
