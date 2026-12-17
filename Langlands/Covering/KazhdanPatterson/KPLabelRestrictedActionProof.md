# Passing from a labelled square to full quotient actions

`kpLabelRestrictedAction` proves `KPLabelRestrictedActionStatement`. The key point is that the test used at infinity is available before choosing the quotient measure, the label or the finite data.

The finite central covering in `kpPureArchimedeanCover` supplies the separation and countability properties of the pure infinite group, with local compactness inherited from the infinite linear group. Apply `kpArchTestSquare_spec` with `kpPureArchimedeanInl` and the given coefficient character. This gives the explicit smooth test and its anti-genuine law.

Let $J$ be inclusion of the label space into the quotient Hilbert space. Applying `kpLabelExtension_range` to the identity and restricting back to that space shows that every vector in it is genuine. This is `kpLabelAction_inl`. The restricted action is unitary, so the new test acts there as the prescribed positive square. For each vector one can pass $J$ through the Bochner integral because the integrand is continuous with compact support. Intertwining of the group actions then identifies the resulting vector with the action of `genuineArchKernel` on the included vector.

For the finite tests the same interchange follows from integrability of a Schwartz–Bruhat test times an isometric orbit. Induction treats every ordered product. For the level projection, $J$ maps fixed vectors to fixed vectors, and unitarity implies that $J^*$ transports fixed vectors in the opposite direction. Pairing with these vectors shows that $J$ takes the orthogonal projection onto the restricted fixed vectors to the ambient fixed-space projection of the included vector.

Composing the three identities and precomposing with the orthogonal projection onto the label space gives the asserted formula. The ambient product thus has the label projection on the right.
