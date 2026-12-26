# Coordinates by restriction of the twisted field space

For the comparison of the local action and the gluing in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.2–3.3 and §4.15, one can use the
scheme of fields of prescribed characteristic itself as local model. This is a
derived construction using pullbacks of twisted groups and spaces. It does
not involve a choice of splitting of the groups.

Let `d` be a map from the power series disc to the curve family, and suppose
`u` is its composite with extension of coefficients `σ` to an algebra `A`.
For a section `r` over `d`, `restrictValue` evaluates it on tests over the
new disc and views the result over the family. `restrictValue_natural` follows
from naturality of `leg` and the slice adjunction. `restrictValue_point`
recovers the section under the inverse comparison of pullbacks.
`comparison_inv_smul` proves equivariance of that inverse by cancelling the
forward comparison and using its equivariance.

Take `r` in the field space `Z₀` of characteristic `a`. Choose a frame of the
reference Higgs bundle on the puncture in the open chart. Assume that the
field of this frame agrees with `restrictValue` of `r` on the puncture.

* `fixedCoordinates` uses the canonical group comparisons for the regular
  centralizer and the structure group. The assumed equality pulls back to
  every test mapping to the puncture. Thus `reference_evaluation` identifies
  the actions in these coordinates.
* `fixedFields` uses the inverse comparison for `Z₀`. Its reference equation
  is the assumed agreement transported by `restrictValue_point`.
* `fixedInvariantFibre` supplies the hypothesis of the Springer comparison of
  `DiscSpringerEquivalence` for the terminal invariant. The comparison is an
  isomorphism, so cancelling its inverse proves monicity and composing with
  its inverse gives a preimage of every point. Both sides of the invariant
  equation map to the terminal object.

The existence of a compatible section and frame is separate from this
construction, as are the flatness, finite presentation, affineness and
separation hypotheses of the equivalences of groupoids.
