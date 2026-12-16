# Joint archimedean test for a signed pair

`SignedTransferData` chooses one matching operator at each infinite place. At the place of the archimedean model the operator comes with a triangular matching. Existence follows by updating a family obtained from `nonempty_matchingOperator` at this one place using `nonempty_triangleMatching`. The family is independent of the signed pair and of the measures.

For a split pair $s$ and an ordinary archimedean Haar measure $\mu$, `SignedTransferData.kernel` applies the joint transfer to `signedJointSource P μ s`. Pulling this source back by `jointCoordinates` recovers the fully averaged signed kernel by `signedJointSource_coordinates`. In particular `fullAverage_signed_ambient` identifies its ordinary spherical compression with the signed combination of squares.

The joint transfer results give continuity, compact support, integrability for any Haar measure on the pure infinite subgroup and the inverse coefficient action. `orbital` applies `jointTransfer_orbital` to this same test for every rational $x$ with regular semisimple $x^n$. The two integrals on the product of centralizer quotients agree after multiplication by their respective products of Weyl factors, for any regular right invariant measures on those quotients.

Under the signed `placeMass` constraint with `unitaryLaw P`, `cancel` applies `IsLiftedTriangle.signed_cancel` using the agreement of the chosen operators. It gives an absolutely convergent integral equal to zero on every continuous lift of the triangular line with repeated entry $a^n$ and constant complementary projections, for each nonzero $a$ and any additive Haar measure. These are archimedean conclusions. They do not assert trace class or global trace comparison.
