# The centralizer of a regular semisimple section

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.4.1 and
Lemma 1.4.3, pp. 12–13, identifies the stabilizer of a regular
semisimple Lie algebra section with the torus constructed from its
cameral cover. This module derives the identification from the
comparison morphism of Lemma 2.1.1 and the cameral description in
§2.4, using the group schemes of a twisted Kostant pair \(K\).

Let \(Z\) be a scheme over the base, \(c\) a section of the
characteristic space over \(Z\) landing in its regular open and \(x\)
a Lie algebra section over \(Z\) with characteristic \(c\). Write
\(J\) for the stabilizer of the Kostant section, \(I_x\) for the
stabilizer of \(x\) and \(L\) for a `CameralTorus` at \(c\). In
`ToralTwist.KostantPair`, `CameralData` records the comparison
\(\chi^*J\to I\) with its normalization on the regular locus, the
inclusion of the regular semisimple locus in that locus, and the
normalized cameral evaluation of \(J\) with its root and chart properties.

For these data, `CameralData.transport` is an isomorphism
\(c^*J\simeq I_x\). Indeed, \(x\) factors through the regular open.
The proof pulls back the isomorphism on that open and uses naturality
of the comparison between iterated and composite pullbacks.
`transport_hom` identifies the resulting map with the pullback of the
specified comparison, including the identification coming from
\(\chi(x)=c\).

`CameralData.cameralIso` composes the inverse of this transport with
the regular evaluation isomorphism \(c^*J\simeq L\).
`cameralIso_matches` and `cameralIso_unique` characterize the resulting
\(I_x\simeq L\) by evaluation in every frame and cameral lift after
precomposition with transport. Uniqueness is relative to the given
comparison and evaluation. For two sections over the same parameter,
`cameralIso_trans_symm` cancels the common evaluation isomorphism.
The resulting identification of their stabilizers is independent of
the chosen cameral torus. `CameralData.isTorus` uses existence of the
twisted Weyl action and cameral torus to deduce that \(I_x\) is a torus.

## Inputs for the construction

Assume finite reduced root data with finite free lattices, the good
characteristic bound for the pinning, and compatibility of the two
outer actions under the identification of character lattices.
`regularSemisimple_le_regular` checks the inclusion in split frames,
using `lieRegularSemisimpleProof` and the frame formula of
`TwistedRegularOrbitStatement`.
`cameralDataOfComparison` preserves a given comparison satisfying
`IsSectionExtension`. It uses `CameralTwistedFixedStatement`,
`CameralTwistedRootStatement` and `CameralTwistedComparisonStatement`
to obtain the root evaluation. `cameralRegularEvaluation` supplies the
charts. `cameralData_nonempty` also takes
`TwistedCentralizerComparisonStatement` and
`TwistedRegularComparisonStatement` to obtain the comparison itself.
These six statement inputs are explicit hypotheses of the construction.
