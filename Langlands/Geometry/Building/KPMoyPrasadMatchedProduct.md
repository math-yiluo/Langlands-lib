# Product comparison from the torus and root squares

`commutes_of_product_representatives` assembles compatible representatives
on the torus image and root blocks into the ambient square. The two
composites of homomorphisms agree on these generators because they take
each compatible pair of Lie representatives to the same class.

`root_value_of_congruenceData` evaluates a root comparison `ρ'` that
commutes with the root congruence comparison of a datum `D'`. The source
model of `D'` and its level are given only up to equality, as `N` and `n`.
Let `z` be a point of the level-`n` congruence subgroup of `N`, and let
`Z` represent its congruence–Lie value. Then `ρ'` sends the image of `z`
in the root block to the class of the image of `Z` in the ambient
generic Lie algebra. The lemma substitutes the two equalities and
applies the square of `D'`.

`IsMoyPrasadProductHom.root_representatives_of_congruenceData` compares
the two restrictions on a root block admitting congruence data. It
transports the pair of models and uses the same class representative
for their common truncated congruence comparison. The restriction
squares send this representative into the respective ambient Lie lattices.
Composition of the root inclusion and the ambient automorphism gives
the equality relating the two representatives.

`two_nsmul_compareIndivisibleRoot_mem`: if `2a` is a relative root, then
twice the transported indivisible root is a relative root of the target
building data. Transport along the isomorphism of split tori is additive
and preserves relative roots (`roots_mem_of_transport_iff`).

`map_compare_parameterPoint`: let `Q` be a unitary chart and `p` a
unitary parameter. The point that the transported chart assigns to `p`,
mapped into the ambient group, is the image under the ambient
isomorphism of the point that `Q` assigns to `p`. This holds by
definition after composing the point maps.

`IsMoyPrasadProductHom.root_representatives_of_unitaryChart` uses the
same unitary parameter in the source chart and the transported chart.
Transport of the corrected tangent value gives compatible representatives
for the two restrictions on this block.

`IsMoyPrasadProductHom.commutes_of_matchingTori_of_rootModels` applies
the affine point comparison, the depth group and lattice transports,
the torus comparison, and the root comparison on every indivisible
block admitting either congruence models or a weight-compatible unitary
chart.

The proof implements the factorwise transport in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §13.5, proof of
Theorem 13.5.1 under alternative (1), using the congruence models and
the unitary coordinates of Appendix C.
