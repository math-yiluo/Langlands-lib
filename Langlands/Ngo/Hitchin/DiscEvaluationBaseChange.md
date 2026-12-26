# Comparing the two evaluations at a reference field

The local centralizer action of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§3.2–3.3, enters the gluing of §4.15. For the twisted model of
`DiscCentralizer` one must compare evaluation after restriction to the disc
with evaluation in a frame of the reference Higgs pair. This page records the
base change calculation needed for that comparison.

Fix a stabilizer evaluation `E`, a characteristic `a` and an object `P` of its
Higgs fibre. Write `Z` for the scheme of fields with characteristic `a` and
`G₀`, `J₀` for the two groups on the curve family. A point of a pullback is
viewed downstairs by the map `point` of the slice adjunction.

* `HiggsFiber.fieldEvaluation_at` takes a point `z` of a pullback of `Z` and a
  further test map `f` over the family. Suppose the restricted field equals
  the field of a frame over the source of `f`. Then the restriction along `f`
  of the evaluation at `z` equals evaluation in that frame on the restricted
  centralizer point. Projection from `Z` gives equality of the underlying
  fields over the curve, so the assertion follows from naturality of `E`.
* `DiscLoop.leg` compares tests for `u = b ≫ d` with tests pushed forward
  successively by `b` and `d`. It is the identity on underlying schemes.
  `leg_natural`, `leg_group` and `leg_field` check naturality and compatibility
  with the two canonical pullback comparisons by projection to the original
  schemes.
* `DiscLoop.reference_evaluation` specializes to extension of coefficients on
  a power series disc. It compares the inverse of the homomorphism value in
  the local action to evaluation on the inverse centralizer point in the
  reference frame. The proof passes inversion through both homomorphisms,
  applies `leg_group` on each side, and uses `fixedCentralizer_hom` and
  `fieldEvaluation_at`.

The frame and the equality of fields are hypotheses. The calculation does
not require the two frames themselves to be equal.
