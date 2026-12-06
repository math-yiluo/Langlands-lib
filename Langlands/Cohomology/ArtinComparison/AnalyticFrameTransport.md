# Transport of algebraic module frames to analytic algebra frames

`pullbackFreeOverIso` transports a free trivialization to the inverse image of its open along a morphism of ringed spaces, with a specified isomorphism identifying the pullback. It uses the preservation of free modules by pullback and the comparison between pullback and restriction to opens.

`pullbackFreeOverIso_ι_apply` identifies the sections in the transported trivialization with the images of the original generators under the adjunction transpose. The identity on the summand inclusions follows from functoriality of pullback and the compatibility of the free module isomorphism with the unit summands. Transposing this identity and evaluating at \(1\) gives the result, since the scalar ring map preserves \(1\).

`analyticFrameOfFree` evaluates a finite free trivialization of the module underlying an analytic algebra at the trivializing open. Naturality of the maps from the unit sheaf shows that the chosen vectors restrict to the corresponding basis on every subopen. `isAnalyticAlgebraFrame_analyticFrameOfFree` uses the inverse of the basis coordinate equivalence to prove that the linear combination map is bijective.

`algebraicFrameAtlas_of_analytification` starts with an algebraic module together with finite free trivializations on an affine cover and an isomorphism from its analytification to the module underlying the analytic algebra. It constructs an `AlgebraicFrameAtlas` in the sense of `ProperGAGAFrames`. On an intersection \(U_a \cap U_b\), each column of the regular transition matrix consists of the coordinates of a restricted vector from the basis on \(U_b\) in the restricted basis from \(U_a\). The transpose sends the regular linear combination to the corresponding holomorphic linear combination, because it is linear for the scalar action through `complexAnalytification`. This proves the frame equation on the analytic intersection.

This construction implements the passage from a locally free algebraization to regular transition matrices in the application of SGA 1, Exposé XII, Théorème 4.4. The hypotheses here give the algebraization and its affine trivializations.
