# The cameral cover for the auxiliary datum

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.9, pp. 51–52,
uses the map \(\alpha:\mathfrak c\to\mathfrak c_1\) to compare regular
centralizers along an arc. `AuxiliaryCameralCoverStatement` gives the
compatibility of cameral covers needed to use the same geometric point
on both sides. It concerns the explicit auxiliary based root datum of
`Langlands.Endoscopy.ConnectedCentreDatum`.

`auxiliaryRestriction` is the homomorphism on toral polynomial rings
induced by character restriction \((q,x)\mapsto q+x\).
`auxiliaryRestriction_action` expresses its equivariance under `weylEquiv`,
so it restricts to `auxiliaryBase` on invariant rings. This is the
coordinate map of \(\alpha\). The functor `auxiliaryTest` views an algebra
over the original base as an algebra over the auxiliary base via this map.

The two data satisfy the same characteristic bound, and pulling back the
auxiliary root discriminant gives the original one. In good characteristic,
for every affine test on the original base, the homomorphism applying
`auxiliaryRestriction` to the polynomial factor and leaving the test
coefficient unchanged is a ring isomorphism between the two cover rings.
This assertion includes tests with nilpotents.

For any arc and free geometric generic lift, composing the lift with
`auxiliaryRestriction` gives a free lift of the composed arc. Its inertia
homomorphism is the original one followed by `weylEquiv`. This last
assertion uses only the freeness of the chosen lift and has no
characteristic bound.
