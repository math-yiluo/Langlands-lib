# A Frobenius calculation for a covering Levi

The unramified reference calculation for Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 154–155, uses the relative constant
of one pinning. `CoveringLevi.MatchedPinning.UnramifiedData` gives
sufficient data for this calculation when the Lie group is the preimage
of a Levi in the simply connected cover. It adapts `UnramifiedPinning`
to `CoveringLevi.MatchedPinning`, using the inversion labels for both
splittings. The inclusion of the Levi in the ambient root system need
only cover the symmetric roots as in `DiagramLeviRoots`.

The reference torus splits over the inertia fixed field. The transfer
roots are the adapted ones of `DiagramNormCharacter` for the spectral
norm. The residue characteristic is odd and does not divide the period.
The ambient word has the `PinnedWord` presentation and the Springer
representative depends only on the inversion set. `lieCoroot` specifies
the image of the Lie coroot product as a product over those same labels,
using the positive Lie parameters and the given integral multiplicities.
Zero multiplicity omits a label. `lieSpringer` specifies its companion
representative by a word depending on the inversion set. These are
hypotheses on the expressions. No existence of such words for an
arbitrary abstract splitting is asserted.

* `units` uses splitting of the torus to obtain the two families of unit
  parameters and triviality of the root characters on units. Given that
  coroot evaluations on units are integral, `positive_mem` also treats
  the opposite embedding of an asymmetric pair. `ambient_r` uses the
  fact that two is a unit for the extra division at a multipliable root.
  `lie_r` uses closure under integral powers.
* A closed torus model, integral pinning transporters and integral letters
  of the two Frobenius words are given. Taking products proves `ambient_n`
  and `lie_n`. `integral` rewrites the relative coordinate at the chosen
  arithmetic Frobenius using the quotient of the two transporters and
  applies the closed model criterion to this product of integral elements.
* On inertia the inversion set agrees with that at the identity. This
  fixes the two embedded Lie products and the ambient product. The
  splitting law at the identity makes the products trivial, proving
  `prod`. The quotient of the transporters is fixed on inertia by
  integrality over the unramified extension.

The two terms defining the dual cochain are assumed constant on inertia.
The cocycle law gives the required value one there. The integral adjoint
subgroup is preserved by the twist, contains the image of the integral
model and the designated torus point, and has torus preimage killed by
the reciprocity valuation. Thus the valuation kills the differential of
every integral point as well. `test` assembles the resulting
`FrobeniusTest`. Applying `MatchedPinning.relative_one` proves that the
relative constant at this reference pinning equals one.
