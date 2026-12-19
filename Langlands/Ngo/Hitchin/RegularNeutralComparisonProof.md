# Neutral comparison on geometric test curves

`regularNeutralComparison` proves `RegularNeutralComparisonStatement` using
`neutralReductionStatement` from `Langlands.Ngo.Hitchin.NeutralReductionProof`.
The comparison uses the component group
consequence of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma
4.10.2, pp. 71–72, for the two Picard constructions of §5.5, pp. 98–99.
The opening of §6.1, p. 104, tests anisotropy by finiteness of the full
Picard component group. Here the aim is to replace that test by finiteness
for the neutral model at each geometric parameter.

## Specialization to a curve

Take a geometric point \(s\colon\operatorname{Spec} L\to A\). The projection
of `testCurve` to \(\operatorname{Spec} L\) is a base change of \(X\to B\),
so it is smooth of relative dimension one, proper and geometrically
connected. By `genericallyRegular_pullback`, the generically regular locus
of `testParameter` is the whole spectrum. Applying `mem_genericallyRegular`
at its unique point gives a point on the test curve mapping into the
regular open.

Write \(Y\) for this curve and \(b\) for its map to the coefficient scheme.
In `compare_on_curve`, smoothness and connectedness over a field give
irreducibility. Local finite type and quasi-compactness give noetherianity,
and the relative dimension gives the bound \(\dim Y\le 1\). The pullback of
\(J\) is smooth and affine. The base change assertion of
`RelativeIdentityComponent.smoothStructure` identifies the pulled-back
inclusion with a representative of the relative identity component.

For each point of the nonempty inverse image of the regular open, the map
from its residue field spectrum followed by \(b\) factors through that open.
`connected_over_open` pastes the two pullback squares and uses the
factorization to express the resulting group as a base change of the
restriction of \(J\). Its geometric connectedness implies connectedness
of the residue fibre. This supplies the last field of `NeutralInclusion`.

`NeutralInclusion.affine` gives affineness of the neutral model over \(Y\).
The component homomorphism goes from the neutral model to the full group.
`NeutralInclusion.surjective_finite_kernel` applies the lifting result
`neutralReductionStatement` to show that this map is surjective with finite
kernel. Thus `NeutralInclusion.anisotropic_iff` gives simultaneous finiteness. Reversing
this equivalence gives the desired test since `Anisotropic` unfolds to
finiteness of the Picard components and `componentsAt` uses these same
components on \(Y\).

## Smoothness and marks

The inclusion of \(J'\) is open, so its composite with the smooth structure
map of \(J\) is smooth. For a mark with `regularAt` equal to the whole base,
`connected_over_open` applies to the parameter and the mark. For \(J'\),
`smoothStructure` gives a geometrically connected representative of the
relative identity component. `IsRelativeIdentityComponent.geometricallyConnected`
transfers the property to \(J'\), and it persists under both pullbacks.
