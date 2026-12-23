# Regularity under length-additive composition

Let \(J\) be a meromorphic family of operators for a Weyl lift, tested on
compact-finite sections in fixed pictures. A multiplier \(c\) is a scalar
meromorphic function on the complex split dual, given on an open dense set.
`A.NormalizedBy J hc` means that \(A\) agrees with \(cJ\) on compact-finite
sections on their common regular domain and has `RegularOnImaginary`.
The latter requires the regular domain of \(A\) to contain every purely
imaginary twist and the operators there and throughout the regular domain
to be continuous on smooth sections. No value of \(cJ\) at a singular
parameter is prescribed.

The following deductions combine the picture comparison and specialization
in `ArchimedeanRegularProduct` with the integral computation in
`ArchimedeanReindex`.

* `NormalizedBy.compare` allows two descriptions of the multiplier that
  agree on any nonempty open set. The identity principle compares the
  scaled families, and transitivity passes the comparison to the assigned
  operators. For continuations of the same integral, `NormalizedBy.unique`
  gives equality on **all smooth sections** wherever both normalized families
  are regular. This uses the measure law, opposite representatives, and
  unitarity of the inducing representation. In particular it applies at
  every imaginary parameter.
* `normalizedBy_leftFamily` uses multiplier one for compact representatives
  carrying the parabolic. `Continuation.normalizedBy_wall` uses the regularized
  wall family of `ArchimedeanWallFamily`. An imaginary twist takes imaginary
  values on the wall direction.
* `Product.regularOnImaginary_join` uses transport of the second parameter
  by the real linear split map. Continuity follows from the composition
  theorem with the representative correction. `Product.normalizedBy_join`
  combines this result with equality of the unnormalized integral families
  for a measure-preserving product chart without cancellation. It assumes
  that the direct multiplier equals the first multiplier times the pulled
  back second multiplier on a nonempty open set.

The last step can be iterated when the intermediate continuations, charts,
admissibility and multiplier identities are given. It does not prove those
inputs or a cancellation law.
