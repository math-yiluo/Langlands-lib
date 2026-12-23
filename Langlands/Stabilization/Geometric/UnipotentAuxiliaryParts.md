# Admissibility of the auxiliary identity parts

This is an internal reduction for the comparison of unipotent terms in
Arthur, *A stable trace formula I*, §§1–2 and §10, pp. 139–140. Two different
support questions arise when restricting the expansion to a semisimple
part. One concerns the invariant indices occurring in a single transfer
row. The other concerns the image of a stable index on an auxiliary group.

For the first question, `DistributionBasis.admissibleΓ_of_identity` lifts
the component of the identity to a global component by surjectivity.
Central translation leaves the Weyl polynomial unchanged. The resulting
singleton consists of the polynomial of a global identity, which is monic
with Weyl discriminant one. It therefore satisfies the valuation condition
at every finite place outside the given set. In `admissibleΔE_of_identity`
the embedding of the support of the transfer row keeps the part fixed.
Every polynomial from the union of the semisimple supports thus comes
from an admissible index. This reasoning also handles the empty row and
uses no finite place inside the given set.

For the second question, `AuxiliaryTransfer.PreservesIdentity` requires
that a stable index with an image lie over the identity modulo the central
torus exactly when its image does. `PreservesIdentity.mapsPart` uses the
forward implication and uniqueness of the original identity part.
`LowerFamilies.identityAuxiliaries` uses the converse and uniqueness of
each auxiliary identity part. Existence here comes from
`UnipotentInductionStatement`, and the first calculation gives the required
admissibility of all extended indices in those parts.

`PlaceLevel.stability` assembles the tensor, stability and support conditions
at the enlarged level. `PlaceFamily.testLaws` combines it with the forward
implication, matching of tests, and the stable span obtained from regular
normalization and the regular stable basis property. These matching,
normalization, basis and image conditions are explicit hypotheses.
