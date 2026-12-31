# Which mixed orbital expansions agree on all group tests?

Fix the real and finite normalizations of `MixedProductExpansion`, with
nonsquare radicands at the selected places. A regular global row `v` has
`halfTrace v` in the number field, the real coefficient of the quadratic
element. When the radicand is globally nonsquare, two such rows have equal
half-trace precisely when their underlying torus points are equal or inverse.
Their finite localizations then have equal tuples of traces. This last
implication follows directly by applying the completion maps to the
half-trace, without requiring a global nonsquare hypothesis.

`orbitalExpansion_eq_iff` describes equality as functions on all pure group
tests. Assume a nonempty finite family of distinct real places, Borel Haar
group measures and Haar torus measures there, and an injective family of
central tuples `z` equipped with the signed real orbit measures `A`.
For any window `W` the two conditions are as follows.

* The regular masses have equal pushforwards by `halfTrace`. Thus even with
  selected finite places an inverse pair in the window contributes a sum.
* For each central index `j` and sign pattern `e`, the two finite masses
  `p j e` have equal pushforwards by `finiteTrace`. Independent inversions
  of the local components preserve this tuple.

For sufficiency, `groupRows_factorsThrough` combines `testTransfer_eq_of_re_eq`
with finite trace invariance. The singular part uses `transferredMass_eq_iff`
from `MixedProductTrace`. This argument also works without injective `z`.
For necessity, `isolate_halfTrace` multiplies the separators of `RealHalfTrace`
by a finite transfer taking value one at the required finite tuple. A single
real embedding distinguishes any two distinct global half-traces. The real
separators kill all the central orbital terms. Applying
`mapDomain_eq_of_separation` recovers the regular pushforward. Subtracting
that contribution leaves the signed real products. `orbitalSum_injective`
separates their coefficients for each finite test, and the converse part
of `transferredMass_eq_iff` recovers their finite trace pushforwards.

`TraceCalibration` requires the singular masses to agree **after finite
trace pushforward** with coefficients calibrated by `CalibratedOrbits` for
the given target masses. `orbitalExpansion_eq_transfer_iff` applies the
criterion to a source expansion and a target expansion composed with the
actual product transfer. It uses the existence and uniqueness of the
calibrated coefficients from `RealProductTorusMatching` and the identity
`Mixed.orbitalExpansion_eq_transfer`. Thus equality on all source tests is
equivalent to regular half-trace equality and `TraceCalibration`.
