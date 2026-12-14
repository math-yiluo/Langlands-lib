# The CM embedding at the retained finite places

For the regular fixed tuple of `HarrisKottwitzTraitCMField`, let $S$ be its
Frobenius field over the CM center $K$, and let $E$ be the totally real base.
For each rational finite place $u$ away from $p$ and each $w$ of $E$ over $u$,
`traitCMAwayEmbedding` supplies an injective $E_w$-algebra map
\[
E_w\otimes_E S \longrightarrow E_w\otimes_E A.
\]
It identifies the two copies of $K$ and carries complex conjugation on the
source to the given involution on the target. These are precisely the
properties bundled in `CMPlaceEmbedding`.

This construction derives from the frame map `traitFrobeniusCenterMap` and
the Weil generator identity. On the generator, its norm and the multiplier
of the framed unit agree by `WeilGenerator.gen_mul_complexConj` and
`traitFramedFrobenius_multiplier`. Cancelling that unit gives the desired
identity. On $K$ it follows by a complex embedding. Induction on the
algebra generated over $K$ then proves the identity on the global field.
The multiplication step uses commutativity of the source to compensate for
reversal of the factors by the target involution.

The frame map fixes $E$ because it fixes $K$. The completed factor map of
`PlaceTensor.CenterMap` is therefore available over $E$, and its injectivity
follows from that of the frame map. Tensor induction shows that projection to
$w$ commutes with the target involution. Finally, $E_w$-linearity extends
the identity on the global field to the whole completed tensor.
