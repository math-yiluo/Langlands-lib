# The paired comparison on the determinant cover

`CriticalPairingStatement` supplies `CriticalTrace.Pair` with the tests
`Criteria.chosen` in either orientation of `CriticalRow.Branches`.
This is the two-site case of the restricted comparison motivated by
Arthur §6.4, pp. 330–332, and Mok §7.4, pp. 201–204.

Fix a simple family, its linear parameter, a distinguished site \(j\),
the site parity data and a `CriticalTrace.Cover` at this parameter.
Let \(e\) be the plane site and \(v\) the companion. Require distinct
underlying indices and membership of both sites in the cover. Thus
\(j\) may be the plane in the regular singleton comparison or the
companion when starting from the doubled block.

Choose global coefficient data for both sites. In the unitary case
assume `ClassicalGLTwist` for the ambient group and `CriticalTrace.Swaps`
for the two data. In the other case assume `StandardModel.SimpleTwist`
and `InnerLifts` at both sites. Retain the ordinary regroupings on the
specified forms, both block models, the plane packet's spectrum and
relative labels, and the rank-one block and connected centralizer at
the companion.

The induction and spectral hypotheses are taken on this very cover at
the radius and class of the linear parameter. They include the induction
at the plane, the companion action and decomposition with the two product
identities, and the finite range and place factorizations in the resulting
expansion. With these inputs the paired tests hold. This construction
does not assert existence of the two ordinary regroupings or of the
spectral and local models.
