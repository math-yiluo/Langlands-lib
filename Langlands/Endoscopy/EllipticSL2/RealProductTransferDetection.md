# What the real transfer image detects

Consider a nonsquare $d$ over a number field, a nonempty finite tuple of distinct real places where $d$ stays nonsquare, a finite set $S$ of finite places and an open finite coordinate window $W$. In `AgreeOnImage`, two functionals on pure torus products with a finite Schwartz–Bruhat factor are compared on every finite complex combination whose summed values over each local norm-one point in $W$ are invariant under independent real inversions. The condition concerns the sum. Individual tensors in it can have arbitrary parity.

Let $z(j)$ be distinct central tuples, with every imaginary coordinate zero. Compare `torusExpansion` with regular coefficient vector $b$ and finite singular masses $c_k$ over $z(\pi(k))$ to a second such expansion with $b',c',\pi'$. Both indexing sets of singular masses are finite and may differ. Then `agreeOnImage_iff` asserts that agreement on this image is equivalent to
\[
 (\operatorname{traceRow})_* b = (\operatorname{traceRow})_* b',\qquad
 \sum_{\pi(k)=j} c_k = \sum_{\pi'(k)=j} c'_k \quad\text{for every }j.
\]
`traceRow` records all finite local points and all selected real half traces. If $S$ is nonempty, a single finite localization already distinguishes rational points. Thus `agreeOnImage_iff_eq` gives equality as functionals on all pure torus products with finite factors, using `traceRow_injective` and `torusExpansion_eq_iff`. This is a detection result for these finite distributions. It makes no assertion of surjectivity onto the full test space.

## Proof

`transferredExpansion_eq_iff` first proves the coefficient criterion for equality after real transfer, with arbitrary real unit parameters and Haar measures on the groups and tori. It uses normalized Jordan measures to rewrite the first distribution as `sourceExpansion` by `existsUnique_calibratedOrbits` and `sourceExpansion_eq_transferred`. Apply `sourceExpansion_eq_transferred_iff` to the second distribution. Nonvanishing of every real transfer factor makes `weights` injective, so the two calibrations agree exactly when the masses collected over each central tuple agree.

`agreeOnImage_iff_transferredExpansion` tests the image condition on the transfer of a single pure source, using `torusValue_transfer_inv`. Conversely `exists_regularAgreement_iff` supplies a matching source for any allowed sum, and `torusExpansion_of_regularAgreement` computes both distributions on that source. `agreeOnImage_iff` combines these lemmas with Haar measures for the Borel structures and unit parameters both equal to one. The resulting criterion is independent of those choices.
