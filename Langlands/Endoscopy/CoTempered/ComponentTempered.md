# Restricting tempered coefficients to an open subgroup

This is a derived way to supply the temperedness input for the Casselman
implication in `ComponentTransferStatement`. The application is motivated by
AGIKMS, arXiv:2410.13504v3, Lemma 7.2.3 on p. 125 and Theorem C.1.3 in
Appendix C. The construction works for an open subgroup \(H\) of a locally
compact group \(G\) provided that every element of \(Z(H)\) belongs to
\(Z(G)\). The center hypothesis is explicit. In particular, the argument
does not require this hypothesis for systems with no proper cuts, where the
exponent implications are vacuous.

`ComponentFunctors.quotientInclusion` maps \(H/Z(H)\) into \(G/Z(G)\).
Injectivity follows since elements of \(H\) central in \(G\) are central in
\(H\). Openness of the subgroup inclusion and both quotient maps makes this
an open embedding. Pullback of ambient Haar measure along the embedding is
Haar, and pushing that pullback forward gives the restriction of ambient
measure to the image.

`ComponentFunctors.tempered` restricts the unitary central character by
`centralCharacter`. Each smooth functional on the restriction is smooth on
the original space by `liftFunctional`, since its open stabilizing subgroup
is open in \(G\). Thus each absolute coefficient on the smaller central
quotient is the pullback of an ambient absolute coefficient. Restricting
the integral gives the \(L^{2+\epsilon}\) bound for each \(\epsilon>0\).
Second countability of \(H/Z(H)\) allows the Haar normalization on this
quotient to be changed using `isTemperedModCenter_iff_haar`.

For a Hausdorff totally disconnected group,
`RationalRealization.temperedRestriction_of_analytic` passes admissibility
and the coefficient bounds to all simple subquotients of the restriction.
It uses `IsTemperedModCenter.of_isSubquotient` and the cofinality of compact
open subgroups. The remaining connected input says that each such analytic
tempered irreducible on \(H\) is normalized-exponent tempered in the
specified rational realization. The resulting `TemperedRestriction` covers
reducible restrictions without any choice of a preferred constituent.
