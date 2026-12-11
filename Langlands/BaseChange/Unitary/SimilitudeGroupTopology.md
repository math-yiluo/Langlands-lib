# Topology of the similitude group and of its standard Levi subgroups

Let `C : SimilitudeModel S n` be a local model of a unitary similitude group whose
coefficient fields `B_w` are nonarchimedean local fields.

* `SimilitudeModel.isClosedEmbedding_toPi`: `toPi : C.G → ∏_w GL_n(B_w)` is a closed
  embedding (from the closed embedding `matrixUnit` of the Library).
* Instances: `C.G` is Hausdorff, second countable, σ-compact and a nonarchimedean group;
  every standard Levi subgroup `C.standardLevi P` is σ-compact and a nonarchimedean group.
  The nonarchimedean property comes from `nonarchimedeanGroup_of_totallyDisconnected`: a
  locally compact, Hausdorff, totally disconnected group has a basis of compact open
  subgroups at the identity (van Dantzig).
* `continuous_principalSeriesBorel_projection h2` and
  `continuous_standardLeviPrincipalSeriesBorel_projection h2 P`: the Levi projections of the
  principal-series Borel data of `C.G` and of `C.standardLevi P` are continuous.
* `principalSeriesBorel_isLimitOfCompactSubgroups h2` and
  `standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P`: their unipotent radicals
  are limits of compact subgroups.

The last two items apply `MatrixModel.continuous_projection` and
`MatrixModel.isLimitOfCompactSubgroups` (module `PrincipalSeriesMatrixTopology`) to the
matrix models `principalSeriesMatrixModel h2` and `standardLeviMatrixModel h2 P` (module
`SimilitudeMatrixModel`), which are closed embeddings by `isClosedEmbedding_toPi`
(`isClosedEmbedding_toPi_comp_standardLevi` for the Levi subgroups, which are closed).
