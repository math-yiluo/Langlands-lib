# Local factors detecting cancellation on the twisted split component

Fix a number field \(F\), an affine split torus \(T\) with specified splitting
indexed by \(I\), and a continuous character \(\chi:T(\mathbb A_F)\to\mathbb C^\times\).
Write \(\chi_{i,w}\) for its restriction in coordinate \(i\) and at the finite
place \(w\), with all other coordinates and places set to one.
`finiteCharacter` uses the inverse of the specified splitting over the finite
adeles, followed by `AdelicGroupPoints.ofFinite`. `localValue` further restricts
along the single-place idele inclusion and evaluates at the indicated integer.

For \(n>0\), `productAbove` is
\[
  P_i(n)=\prod_{w\mid n}\chi_{i,w}(n).
\]
The index set is `nonunitPlaces` of the principal idele of \(n\).
`mem_nonunitPlaces_principalNat_iff` identifies membership with
\(n\in\mathfrak p_w\) by comparing the valuation on the completion with
the valuation on the field.

`finitePart_torsion_iff` says that the value on the entire finite part of the
principal dilation has finite order exactly when \(P_i(n)\) has finite order.
For a twisted split component of a connected reductive group, suppose that
\(\chi\) is trivial on principal points and its positive restriction agrees
with the given product of archimedean multipliers along the embedding.
Then `cancel_iff_productAbove` gives the equivalence
\[
  \mathrm{multiplier}(a)=1
  \quad\Longleftrightarrow\quad
  \forall i,\quad P_i(2),P_i(3)\text{ have finite order}.
\]
The test allows cancellation between places above a single rational prime.
`productAbove_torsion` gives the sufficient condition of torsion at each place
separately. The identification with the archimedean multipliers and triviality
on principal points remain hypotheses.

## Derivation

This is an internal refinement of `Dilation.cancel_iff` in `ArchCentralPrimes`.
`integral_torsion` restricts a continuous complex character to the product
of the local integral unit groups. Compactness of each completed integer
ring gives compactness of its units. The product is compact and totally
disconnected, hence has a basis of open subgroups by van Dantzig's theorem.
The complex character has open kernel by
`Langlands.isOpen_ker_of_continuous_complex_character`. Its kernel has
finite index by compactness, and the index kills every character value.

For an arbitrary idele, `finite_torsion_iff` uses the actual finite partial
product from `Global.Factors.HeckeMultiplicativeProductFormula`. Its finite
coordinates agree with the idele at the nonunit places and are one elsewhere.
The remaining finite component is a product of integral units, so its value
can be removed in either direction of the torsion test. This argument requires
no unramifiedness or uniform bound on the orders supplied as local input.
`finitePart_value` uses `PositiveRealTorus.coordinates_affineMap` for both
the diagonal algebra map and the projection
`Langlands.GaloisRepresentation.finitePart` from
[HeckeAvatarFinitePartProof](../../Galois/HeckeAvatarFinitePartProof.md).
It identifies this
calculation with the principal dilation of the actual torus. Substituting
the resulting torsion test at \(2\) and \(3\) proves the claimed criterion.
