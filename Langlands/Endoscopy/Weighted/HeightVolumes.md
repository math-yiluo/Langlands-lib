# Uniform spans for local height weights

Fix local Levi data \(C\), a frame \(e\), and a bijective evaluation
map from the fixed Levi flat to the real dual of the rational characters.
`LocalLevi.exists_fg_weightedUnit` gives a finitely generated additive
subgroup of \(\mathbb C\) containing all the weighted unit values of
the following local Levi data \(A\), over fields of a given universe.
The root datum, group action, Levi subset and frame are fixed, and
evaluation for \(A\) must also be bijective.
`LocalLevi.CharactersPersist C A` requires each rational character
of \(C.M\) to have a rational character of \(A.M\) with the same
restriction in the common torus lattice. This is an explicit condition
on the two realizations. No choice of an additive map matching those
characters is required.

The result combines the rational character lattice theorem with the
finite convex hull volume bound. It provides the additive control needed
when weighted double coset counts are compared over varying fields.

* `LeviHeight.integralImage` is the image of the integer dual under
  scalar inclusion followed by projection. It is finitely generated for
  the base Levi by `rationalCharacterLattice`.
* Lift a negative valuation height of \(A.M\) to the common fixed flat.
  Evaluating that vector on a base character yields an integer. Indeed,
  choose a matching character and use `LeviHeight.lift_apply` to read
  the integer order on \(A.M\). Since the evaluation is additive and
  \(\mathbb Z\to\mathbb R\) is injective, these integers are additive
  on the base character group. Lifting the base evaluation gives back the
  same vector. Thus `LocalLevi.project_mem` puts its orthogonal projection
  in the base integral image.
* Apply `exists_fg_hullVolumes` with Euclidean measure on the relative
  flat. On a representative of the centralizer quotient, `LocalOrbit.weight`
  gives the hull volume of the projected negatives of Iwasawa heights.
  The preceding calculation applies to every vertex. Multiplying by the
  unit indicator either preserves that volume or gives zero. Finally take
  the image of the resulting real subgroup under \(\mathbb R\to\mathbb C\).
