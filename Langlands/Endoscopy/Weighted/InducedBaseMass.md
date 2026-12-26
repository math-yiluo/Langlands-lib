# The common unweighted integral in the induced rows

`LocalData.DecomposedPlace.commonMass_of_base` reduces the unweighted
tests at an auxiliary place to one comparison and one nonvanishing
statement. It applies to all the induced rows of the original diagram and
all the additional rows of the proper Levis. It assumes the invariant
frame and `LocalFaceModelStatement` over the auxiliary field.

This is a consequence of the bottom Levi calculation in the peeling
argument of Halleck-Dubé, §16.4, especially Lemmas 16.17 and 16.20–16.22
(pp. 155–165). Here the integral models of the different rows may be
chosen independently. Their agreement is proved using the face comparison.

For an induced datum with a normalized realization at a place,
`AtPlace.ordinary` is its local family value with coefficients one
at the restricted parameter. `AtPlace.ordinary_face` identifies the
ordinary value of another realization on a selected face with the
corresponding local Levi value of the first. It presents the two local
blocks as retained blocks, uses the integral face embedding in the common
torus coordinates, and applies `KeptModel.value`. The unused removed
block in each presentation is a second copy of the retained block.

The bottom face always has ambient index set $S$, the endoscopic Levi
roots, by `nodeAt_bot`. Since the bottom value is the unweighted mass,
`AtPlace.mass_eq_base` identifies this mass with the ordinary value for
any induced realization at $S$. This also works for a row with no proper
face. `base_atPlace_nonempty` supplies a base realization by restricting
the admitted bottom datum and applying normalized local model existence
under the prime and chamber hypotheses.

Finally, the invariant frame restricts to the decomposition group after
twisting. The same base calculation applies to each of its induced rows.
The result leaves open whether the original integral with its prescribed
character equals the ordinary value at $S$ and whether that value is
nonzero.
