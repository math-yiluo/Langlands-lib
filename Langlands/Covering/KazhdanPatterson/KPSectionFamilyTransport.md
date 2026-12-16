# Varying a transported test at one finite place

`sectionTransport e f` carries an indexed family of Schwartz–Bruhat tests from
one topological group to another by composing with the inverse of `e`. The
pullback in `Hecke.TestFunction` supplies local constancy and compact support.
`sectionTransport_level` pulls a common neighborhood of right invariance back
along the continuous inverse. For tests on covers, `sectionTransport_anti`
uses compatibility of the coefficient embeddings and their characters to
preserve anti-genuineness.

These facts apply to the two families of `KPSectionTestFamily`. In particular
`sectionLinearFamily_level` and `sectionCoverFamily_level` give the required
neighborhoods simultaneously for the Cartan member and all the regular
interpolants.

`finiteTensor_levels` assumes a family of pairs satisfying `kpTraceTensorFactors`.
All finite factors away from a distinguished place are fixed. The finite
factors of a reference pair are locally constant and each side has a common
neighborhood of right invariance at the distinguished place. Then each of
the two families of finite tensors has a common compact open right level,
and each tensor has compact support.

The proof applies `HasLocalRightLevels.of_single`. At almost every place the
ordinary factor is the subgroup indicator, and the covered factor is a level
unit by `kpTraceTensorFactors.levelUnit`. Right multiplication by the subgroup
preserves both, using `kpTraceLevelUnit.right` on the cover. The finite
adelic conclusions follow from `KPArchCommonLevel` and `KPArchFiniteSupport`.
