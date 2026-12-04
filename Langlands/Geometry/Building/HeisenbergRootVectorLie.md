# Intrinsic root vectors of Heisenberg chart tangents

Let `H` be a smooth affine group over a field `k` with a split torus `S → H`, and let
`a` be a relative root with no higher multiples among the roots. For a rational point
`g` of the root group of `a`, `rootVectorLie` is the intrinsic tangent vector of weight
`a` attached to `g`. This module compares that vector with tangents written in other
coordinates, as needed for the unitary root groups of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Appendix C.

- `map_representedRootLie_eq_rootVectorLie`: if `j : U → H` represents the root
  subgroup of `a`, the tangent of `U` given by the intrinsic root coordinate of a
  rational point `w` maps under the differential of `j` to `rootVectorLie (j w)`. Both
  sides are the same weight vector, read through the identification of the Lie algebra
  of `U` with the weight space of `a`.
- `IsBlockVectorLie.apply_mul_of_double`: a block vector coordinate `θ` (an additive
  map on the root group of `a`, with values in the weight-`a` space, vanishing on the
  doubled root group) satisfies `θ (v w) = θ v` when `w` lies in the root group of `2a`.

For a multipliable root `a`, let `N` be a Heisenberg normal form of the root group `U`
with natural vector coordinates `e` on `V = U / U_{2a}` and `e₂` on `U_{2a}`, and with a
bilinear commutator pairing.

- `HeisenbergNormalForm.map_lieOf_center_eq_rootVectorLie`: if `e₂` are weight
  coordinates for `2a`, the chart tangent with zero vector part and central part the
  coordinates of a rational point `w` of `U_{2a}` maps under the differential of `j`
  to `rootVectorLie (j₂ w)`. The chart tangent is the image of the intrinsic tangent of
  `w` under the inclusion of `U_{2a}` into `U`, by the uniqueness of chart tangents
  with given vector and central parts. The previous statement for `j₂` then applies.
- `HeisenbergNormalForm.map_lieOf_ratVec_eq_of_isBlockVectorLie`: if moreover `e` are
  weight coordinates for `a` and no multiple `n a` with `n ≥ 3` is a root, then for every
  block vector coordinate `θ` the chart tangent whose vector part is the vector chart
  coordinate of a rational point `g` of `U` and whose central part is zero maps to
  `θ (j g)`. The chart tangent is the quotient root-point Lie vector, which satisfies
  the infinitesimal torus-commutator characterization modulo the doubled root. The
  value `θ (j g)` satisfies the same characterization, and
  `IsTorusCommutatorTangent.eq_of_double` identifies the two vectors.
