# Orbital measures on a rational twisted group

Fix an affine group scheme of finite type over a nonarchimedean local field,
an automorphism and a two-sided Haar measure on the rational points.
`PrincipalCuts.OrbitalMeasures.ofHaar` constructs the orbital measure data for
the twisted space using a prescribed model and a Haar measure on the neutral
centralizer at each strongly regular point. `OrbitalMeasures.choose` selects
these inputs by existence. The latter construction asserts no compatibility
of these choices under transfer to another group.

The ingredients follow from the definition of strong regularity in
`SimultaneousTransfer.Source` and the represented fixed-point description.

* The full stabilizer is the image of the rational points of the centralizer
  model by `schemeCentralizer`. Commutativity of the model therefore gives
  commutativity of the stabilizer. The same theorem identifies the relevant
  coset space with `IdentityComponent.RationalComponentQuotient`, which is
  finite.
* The fixed subgroup of the twisted adjoint action admits a closed
  representative because the ambient group scheme is separated. Uniqueness
  of the representative gives a closed immersion for the chosen model too.
  Composing with the inclusion of the identity component gives another closed
  immersion. Both maps induce closed embeddings on rational points.
* `Counting.ofHaar` now gives the two quotient measures and the Weil formula
  with counting measure on the finite intermediate quotient. `OrbitalMeasures.pair`
  implements this step for a single point.
