# Arithmetic charts of double-quotient level spaces

Let a group `Γ` act by homeomorphisms on a topological space `X`.
Let `ι : Γ → G` be a group homomorphism to a group `G` with a topology
in which multiplication by a fixed element is continuous on the left
and on the right. For an open subgroup `K` of `G` and `g ∈ G`,
`componentStabilizer` is the inverse image of `g K g⁻¹` under `ι`.
`componentMap` sends the orbit class of `x` under this stabilizer to the
actual `LevelSpace` class of `(x,g)`. Comparing two pairs with the same
finite coordinate gives precisely the stabilizer relation, which makes the
chart injective.

The projection to the level is open because the saturation of an open set
is a union of homeomorphic translates. The image of an open set in a
chart is the projection of the product of its preimage in `X` with the
open coset `g K`. Thus `componentHomeomorph` identifies the chart quotient
with its open image. The chart images cover the level and coincide or are
disjoint according to the finite double cosets. A level is Hausdorff
exactly when each chart is Hausdorff. Points in a common chart separate
inside its open image, and disjoint chart images separate the other pairs.

The construction is the open-subgroup quotient argument in J. S. Milne,
*Introduction to Shimura Varieties*, §5, Lemma 5.13, printed pp. 306–307
(PDF pp. 318–319). Milne's summands are connected quotients of `X⁺`.
The paragraph following the lemma obtains arithmetic locally symmetric
varieties for sufficiently small `K`. The charts here use the supplied
whole domain and the full acting group, so each chart can include several
connected components. The topology argument needs only openness of `K`.
Literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
