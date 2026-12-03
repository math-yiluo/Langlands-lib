# Apartments containing a split torus over the maximal unramified field

Let \(K=F^{\mathrm{ur}}\), let \(R\) be its valuation ring, and let \(B\) be
the supplied integer-valuation building data for a connected reductive
\(K\)-group \(H\). Write \(i:S\hookrightarrow H\) for a closed split subtorus.
The subgroup `characterValuationKernel` of \(S(K)\) is its bounded part
\(S(R)\).

`UnitFixedSplitApartmentStatement` concerns a nonempty bounded subset
\(\Omega\) of the coordinates of a translated apartment. If \(S(R)\) fixes
its image pointwise, `exists_translatedApartment_of_unitFixed` gives another
translated apartment with the same images at the coordinates in \(\Omega\).
Inclusion of \(S\) in its torus is expressed by a factorization of \(i\)
through the reference maximal split torus followed by conjugation.
`exists_translatedApartment_of_unitFixed_pair` applies this result to a pair
of points in a common apartment. Conversely,
`unit_smul_translatedApartmentMap` shows that the unit points fix each point
of a translated apartment with such a torus factorization.
`exists_translatedApartment_torusFactor` supplies a torus factorization
without prescribing points by extension to a maximal split torus and rational
conjugacy.

The proof of subset containment takes the full smooth model of the image
of \(\Omega\) and its relative identity component. The bounded points of
both \(S\) and the original chart torus belong to the full model because
they fix \(\Omega\) and map into the character-valuation kernel of \(H\).
The split torus extension theorem supplies closed integral split tori with
these generic fibres. Their geometrically connected fibres allow them to
factor through the neutral model. The special fibre of the chart torus is
maximal in the neutral special fibre by generic maximal splitness. As the
residue field is algebraically closed, it is also maximal split there.
`IntegralModel.exists_integralPoint_subtorus_factor` compares the two tori
over the residue field and lifts the transporter over \(R\). Its generic
point fixes the image of \(\Omega\), which gives the new chart and the
coordinate equalities.

The containment argument is the full-unit case of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 12.1.4
(pp. 438–439), using the explicit reduced apartment and the full and neutral
integral models. The pair formulation uses the common-apartment theorem,
leading to the apartment description used in Corollary 12.1.5(2) (p. 439).
