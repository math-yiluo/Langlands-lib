# The adelic block map for even special orthogonal groups

`Langlands.Global.EvenOrthogonalGroupScheme.adelicLeviHom K m d c` is a group
homomorphism for a number field `K`, `m : ℕ`, a discriminant representative
`d : Kˣ` and cuts `c : EvenOrthogonal.Cuts m`. Write `A` for the adele ring,
`G = evenSO K m d`, `M = standardLevi K m d True c` and
`G₋ = evenSO K (m - c.last) d`. The map has type

`(∏ k : c.ends, GL_{c.width k}(A)) × G₋(A) → M(A)`.

This is the forward map in the product description of the global Levi in
Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §2.3, p. 84 after Lemma 2.3.3. See also (2.3.4) on p. 80
for the paired general linear blocks and (2.3.11) on p. 83 for the local
representation. The construction specializes that description to the
connected group of the discriminant form. It gives a homomorphism on adelic
points. The module proves no assertion of bijectivity or scheme isomorphism.

## Coordinates and the form

In the cell coordinates of `c.widen`, the matrix has the general linear
blocks `a k` on the left, the reindexed matrix of `h ∈ G₋(A)` in the middle
and the inverse transposes of the `a k` on the right. The widening allows
for the two central coordinates even when `c.last = m`. The index `.sp`
in `ClassicalMatrixModel.leviBlockHom` selects the even dimensional layout.
The Gram matrix used for the group is `gram K m d`, with central coefficients
`2` and `-2d`. The middle reindexing `residualEquiv` extends `resEquiv` to
commutative rings and commutes with maps to fields.

Over a field with `2 ≠ 0`, the Gram permutation exchanges the outer cells
and restricts to the smaller Gram permutation on the middle coordinates.
The outer Gram coefficients are one and the middle ones agree with those of
`G₋`. Entrywise inverse transposition and conjugation by the Gram matrix
therefore leave the outer blocks in place and twist the middle block by the
smaller Gram matrix (`twist_block`). The outer determinants cancel and
reindexing preserves the middle determinant. This proves `block_mem_points_iff`.

## Passage to the adeles

`map_equations_iff` identifies the form and determinant equations after
applying a ring homomorphism to a field. The discriminant in the target is
the image of `d` along the composite from `K`. Applying the field calculation
after evaluation at each infinite and finite place proves both equations
for the adelic block matrix by extensionality. Its entries vanish across
distinct cut weights, so `leviFamilyHom` lands in the standard Levi. Finally
`adelicLeviHom` uses the point comparisons for the general linear, form
isometry and Levi group schemes to express this map on `AdelicGroupPoints`.
