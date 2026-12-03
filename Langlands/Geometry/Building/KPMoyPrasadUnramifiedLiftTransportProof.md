# Rational automorphisms transport unramified apartment lifts

`Langlands.Geometry.Building.moyPrasadUnramifiedLiftTransport` proves
`MoyPrasadUnramifiedLiftTransportStatement.{u}`. Write \(K=F^{\mathrm{ur}}\)
and \([x]\) for the image of an apartment point in its reduced building.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 9.2.7
identifies the building over \(F\) with the Galois-fixed building over \(K\).
Proposition 9.3.13 identifies the apartment of a maximal \(F\)-split
torus \(S\) with the locus fixed by both Galois and the maximal bounded
subgroup of \(S(K)\). The apartment description is used with the
authors' corrections of 1 November 2024 to Proposition 9.3.13.
Section 7.6 gives the quotient description used for comparisons between
matched tori. Section 9.6.6 relates the fixed apartment to the apartment
of descended valuations. The transport result applies these facts to
the two chosen apartment lifts.

## Lean proof

`normalizeChart` chooses \(d\in G(F)\) so that
\(\varphi=\operatorname{Int}(d)\circ\theta\) preserves the reference
split torus \(S\). Its based chart \(\Phi_0\) carries the reference
apartment onto itself. The composite of \(\Phi_0^{-1}\), the given
chart \(\Phi\) and the action of \(d\) is an equivariant building
automorphism for the identity on \(G(F)\).
`chapterSevenBuildingAxioms` and
`apply_apartmentMap_eq_of_isEquivariantBuildingIso` identify it with
the identity on the reference apartment. Equivariance then gives
\(\Phi_0(z)=d\cdot\Phi(z)\) throughout the building.

Choose \(g\in G(K)\) so that
\(\operatorname{Int}(g)\circ\theta_K\) matches the two upstairs tori, and
let \(U\) be the resulting `buildingComparison`. If \(d_K\) is the
extension of \(d\), the map \(W(z)=d_K\cdot(g^{-1}\cdot U(z))\) is
equivariant along \(\varphi_K\). To check Galois fixedness of the
images of lifted apartment points, first transport their valuation
families along \(\theta_K\), which commutes with coefficient conjugation
by `rationalConjugate_map`. Then apply
`galoisQuotientAction_inv_smul_transport` to the inner-conjugation
comparison. Transport of families respects composition, so the resulting
comparison is \(g^{-1}\cdot U\) at these points. Galois fixes \(d_K\).
The torus isomorphism induced by \(\varphi_K\) preserves the
character-valuation kernel, so equivariance of \(W\) carries fixedness
under the maximal bounded subgroup of \(S(K)\) to the target.

The map \(E=W\circ L.\mathrm{buildingMap}\circ\Phi_0^{-1}\) is
\(G(F)\)-equivariant through extension to \(G(K)\). Its chart is affine
by `descentAffineMap` and the affine apartment comparison for \(U\).
The two fixedness checks and `exists_eq_apartmentMap_e` put the chart
image of \(E\) in the apartment image of \(L'.\mathrm{buildingMap}\).
`ReferenceApartmentDescent.eq_on_apartment_of_affine_chart` identifies
both maps with the reference descent on the apartment, and equivariance
extends the equality to every point. Evaluating at
\(\Phi_0([x])=d\cdot[x']\) and canceling \(d_K\) gives
\[
U([L.e(x)])=g\cdot[L'.e(x')],
\]
the required upstairs point relation with the chosen matching torus
isomorphism.
