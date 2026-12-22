# From local operators to ordinary transfer

The lemma and formula (2) in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, IV.2.1, p. 443, compare actions on
matching functions. This module gives the tensor argument for applying
such a comparison to the ordinary transfer of Arthur, *A stable trace
formula I*, §4, pp. 61–65.

`InfinityOp` is a linear operator on the entire smooth block at infinity
which induces an operator on orbital classes. Its extension acts by the
identity at all finite places, so it preserves the reference tests almost
everywhere. `InfinityCompatibility` asks for preservation of the joint
matching equations. For the extended operators this gives
`LocalCompatibility`, which also allows nontrivial finite operators with
the corresponding compatibility.

These hypotheses use classical orbital integrals. The joint and finite
change of normalization formulas in `PlaceMatching` turn them into
preservation of the normalized rows. With the local existence,
determination and fundamental lemma hypotheses for transfer,
`atPlaces` and `adelic` follow from `TransferTransport`. The corresponding
transpose identities are stated for linear functionals on stable orbital
classes. In particular an eigenfunctional for the target action pulls
back to an eigenfunctional equation with the same eigenvalue on the
source. The pullback may vanish. The specific operator, its descent to
orbital classes and the local compatibility are inputs here.
