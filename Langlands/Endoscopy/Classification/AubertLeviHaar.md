# Haar measure on the groups of principal descent

The analytic conditions in `PrincipalData.ChambersOver` include right
invariance of the given Haar measures and second countability of the Levi
groups. The results here derive those conditions from the group models
without changing the normalization of a measure.

`LocalGroup.ReductivePoints` means that a topological group is isomorphic
to the rational points of a connected reductive group over the specified
nonarchimedean local field. For such a group, `ReductivePoints.haar`
uses `rationalReductiveUnimodularity` with `standardCocharacter` to show
that the modular character on the rational points is trivial. Consequently
their Haar measure is right invariant. A topological group isomorphism
transports unimodularity and second countability to the given group.

For `GLComparison.ambientHaar` the comparison itself identifies the target
with a general linear group over the matrix field. For `CutLevi.haar` the
cut coordinates identify the Levi with a finite product of general linear
groups over that same field. The proofs use `isMulRightInvariant_generalLinear`
and `levi_haar_rightInvariant` respectively, with second countability on
the product coming from the individual blocks.
