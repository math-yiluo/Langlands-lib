# Full fixers in an inherited Levi

The theorem `leviFixes` proves `LeviFixesStatement` from `FacetLeviFixes`.
For a rational parabolic `J` of an inherited realization `Y`, let
\(l\colon L\to G\) be its Levi inclusion `J.l`. At any position \(v\)
of the ambient transport, under the hypotheses of that statement, we have
\[
L(F)_v = l(F)^{-1}(G(F)_v).
\]
Here fixing \(v\) requires both zero valuation height and preservation of
the split Lie algebra filtration at every depth.

For the inclusion from left to right, `leviInclusion_of_facetExtension`
applies `facetExtensionStatement` from `FacetExtensionProof` with both
positions equal to \(v\). By `Chart.carries_self_iff`, fixing \(v\) in the
Levi means carrying \(v\) to itself. The motion theorem transfers this
property to the image in the ambient group, where the same equivalence
gives membership in \(G(F)_v\).

The reduction `leviFixes_of_leviInclusion` in `FacetLeviInclusion` applies
this inclusion using `Y.realizes`, `Y.words`, the restriction `J.restricts`
and the rational Levi factorization in `J.Q`. For the converse it uses
`J.restricts.fixes_of_map`. The differential identifies the Levi filtration
with the restriction of the ambient filtration and intertwines the adjoint
actions. The preimage of the compact ambient fixer under the closed embedding
on rational points is compact, so every rational character of the Levi has
norm one there. This gives the required vanishing of the Levi height.
