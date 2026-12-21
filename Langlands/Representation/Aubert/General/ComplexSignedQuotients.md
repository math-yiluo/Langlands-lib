# The normalized complex as signed degrees with terminal quotients

`Complex.signedQuotients` presents the actual normalized Aubert complex and its retained quotients in the format of `CutComplex.SignedQuotients`. The terms are the `inductionJacquetFunctor` functors and the quotients are the `terminalFunctor` functors. The construction assumes compactness of the left quotients by the parabolics in the family.

`edgeNat` uses the naturality of each transition. `summandInclusionNat` inserts the vector at one coordinate and `summandProjectionNat` evaluates there. The two operations satisfy the direct sum identities. The proof checks composites of an inclusion with a projection on vectors, then tests the sum of projectors on all inclusions. The outgoing expansion of the differential follows objectwise from `summandInclusion_degreeMorphism`, and exactness at the terminal projection follows from `incomingDifferentialNat_exact` in degrees zero and positive.

This gives the interface for applying the signed face calculation to the normalized functors of AGIKMS Appendix B.1–B.2.
