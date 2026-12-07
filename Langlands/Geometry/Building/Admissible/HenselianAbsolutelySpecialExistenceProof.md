# Adapted pairs with an absolutely special source point

The theorem `henselianAbsolutelySpecialExistence` proves
`HenselianAbsolutelySpecialExistenceStatement`. The private construction
`exists_absolutelySpecial_adaptedPair` derives the statement from
`QuasiSplitAbsolutelySpecialStatement`, and the public theorem supplies the
Library proof `quasiSplitAbsolutelySpecial` (KP Proposition 7.11.4) for that
hypothesis. The construction applies the Library theorem
`henselianAbsolutelySpecialAdapted` (a proof of
`HenselianAbsolutelySpecialAdaptedStatement`) for the closest-point step.
The proof follows the existence argument of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition 14.8.4 (printed p. 508, PDF p. 539).

Let \(K=F^{\mathrm{ur}}\). The source is quasi-split over \(K\) by
`MaximalUnramified.isQuasiSplit`. The existence clause of
`QuasiSplitAbsolutelySpecialStatement` supplies a point \(x\) of the reduced
source building that is absolutely special for the family determined by the
given centralizer datum. The centralizers of the displayed maximal split tori
give maximal tori of \(G\) and \(H\). Take a common finite Galois splitting
field \(L/K\) for them with its normalized integer valuation
(`henselianExtensionValuation`) and the corresponding ramification index
(`henselianRamificationIndex`).

Over \(L\) the two tori are maximal split. The connected reductive base changes
admit compatible apartment and centralizer data by `quasiSplitIntegerApartmentExistence`.
Applying `galoisScalarExtension` to these data gives the reduced building
embeddings \(\theta_G\) and \(\theta_H\).

The upper target building has a complete invariant root metric.
The source norm-one stabilizer of \(\theta_G(x)\) and the target sharp fixer
of an apartment are bounded by `isAlgebraicallyBounded_oneStabilizer_of_extension`
and inclusion of the sharp fixer in the corresponding norm-one stabilizer.
Then `exists_enlargedStabilizer_le_comap_of_bounded` gives an upstairs point
\(y_1\) whose stabilizer contains the image of the source stabilizer, with
zero central coordinates on both sides.

The closest-point conclusion of `henselianAbsolutelySpecialAdapted`
gives a minimizer \(y\) of \(d(\theta_H(y),y_1)\). It yields adaptedness
for any central coordinates, so the proof takes both coordinates to be zero.
The reduced source projection is still \(x\), which gives the required absolute
specialness of the enlarged source point.
