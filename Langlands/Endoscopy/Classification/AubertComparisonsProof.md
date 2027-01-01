# Proof of the joint virtual comparison

The theorem `aubertComparisons` proves [AubertComparisonsStatement](AubertComparisons.md) with a single set of models for the two comparisons. It implements the virtual transfer step in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §5.4, proof of Theorem 5.4.1, pp. 102–103 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The only character relations assumed in the comparison are `ECR1` and `ECR2` at the exchanged tempered key. The two compatibilities with Aubert duality follow from the geometric and induction hypotheses.

Write \(A_x(s,f)\) for the virtual sum `AubertRow.sum` at the key \(x\) and component representative \(s\), with duality `U.J`. On a principal matching pair \((\tilde f,t)\) the result is
\[
  Y.\mathrm{cuts}(\tilde f)=A_x(0,t).
\]
For every \(s\), if \(f\) is supported on the specified component and matches the ordered pair \((t_+,t_-)\), the result is
\[
  A_x(s,f)=A_{x_+}(0,t_+)\,A_{x_-}(0,t_-).
\]
Here \(x_\pm\) are the keys of the two chosen twists. `sideSum` transports each connected test to its key. The witness `cl` proves both degree bounds and co-temperedness at both keys, so the sums use the same family `U`. The support condition includes the outer component when present.

## Principal transfer

`GLComparison.baseSteps` assembles the base-field descent results. Incidence on translated cosets and the deep-level coset expansion give matching for the translated tests. The lifts compare traces at large powers, and `principalJacquet` recovers the comparison at power zero. The Levi bifactor relation lifts restrictions, giving descent of matching to constant terms. The trace charts and normalized induction trace formulas then give the induction comparison on the same rows. The field of the norm datum can differ from the field of the general linear matrices.

`LocalSystem.principal_of_geometry` uses these results with the rational rows supplied by the norm and factor data. The norm row, incidence, factor line and family theorems give the chamber calculation. At zero it uses the relabeled ordinary cuts with their given induction model. Comparison of the two matching charts and the principal identity at the exchanged key yield the assertion on principal tests.

## Ordered transfer

At each component the mixed regular evaluations give density, and generation from product tests in the reference chart gives the grid span by `orderedRegular`. The restriction and partition theorems use the Levi bifactor to give measured descent and the weight comparison. `testGeometry_of_weights` combines these with strict orbital descent, the matching theorem and the Levi charts. This gives transfer on supported tests by `orderedCriteria`. The signs follow from the inner discriminants and the specified relabeling. The ambient induction model at zero is the same one used in the principal transfer.

`OrderedData.of_catalog` uses field exchange to compare the twists and the labels of all the factors. `endoscopic_of_ordered` applies `orderedAubert` and the catalog and label theorems using the regular rows at the original key. It yields the closure witness and the ordered test identity from the second tempered relation.

## Application

`LocalSystem.aubert_of_charts` applies the comparison to the row normalization of a point system. It takes the two exchanged identities from the tempered input at the ambient degree and supplies the resulting virtual identities to [localAubert](LocalAubertProof.md). This application also assumes assignment, the star and virtual character formulas and detection of the scalar in the twisted character. `Y.normalized` uses detection to identify the extended twisted character with the packet sign times `Y.cuts`. The conclusions include the prescribed pairing, the character relations and multiplicity freedom of the table packet.

With the trivial endpoint hypothesis, `localIndex`, `pointPrincipal_iff` and `pointEndoscopic_iff` convert both the resulting character identities and the intermediate transfer identities to subgroup indices. Write \(c_G\) for the row index divided by the index of the identity subgroup of points. The conversion from row tests to point tests scales the connected principal test by \(c_G^{-1}\) and the positive endoscopic test by \(c_G/(c_{G_+}c_{G_-})\). The negative test, the ambient test and its support condition stay fixed.

## A common measured atlas

`aubertComparisons_onAtlas` assumes the point transfer table at the given extension is the table of a single atlas. Applying `Transfers.row` to this equality identifies the transfer system in `aubertComparisons` with the row system of the atlas. `localIndex` converts the two point character relations at the exchanged key to the required row relations. The result contains both virtual comparisons in both normalizations with a common closure witness, twisted cuts and ordered choices.

`Atlas.PrincipalCharts` specifies the two measured entries of that atlas with common factors and Whittaker normalization. It includes the scheme model, Haar agreement, reductivity, cut data and rational ray condition for the original factors. `PrincipalCharts.geometry` reads both matching predicates from these entries and moves the index correction onto the factors. Equality of the packet groups identifies the two scalars. `RationalRays.scaled` carries the original central translations to the corrected factors because the choice of representatives in `MatchingData.ofFactors` is unchanged.

For the ordered diagram the hypotheses include `MeasuredRows` at each component and `LeviRows` at each parabolic and Weyl index. These require the measured orbit maps, correspondences of classes, weights and local solutions on the Levis. `MeasuredRows.charts` and `leviCharts_of_measured` give the test and mixed evaluation inputs. The reference charts with product tests, restriction, class descent, induction, catalog, twist and original row hypotheses of the comparison are retained. Finally, triviality at the endpoint and the virtual character formula allow passage to the two point identities.
