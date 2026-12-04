# The unramified Moy–Prasad root-block comparison

`Langlands.Geometry.Building.unramifiedMoyPrasadRootComparison` proves
`UnramifiedMoyPrasadRootComparisonStatement` at arbitrary universe. For depths
\(0<r\le s\le 2r\) and each indivisible root block, it constructs a comparison with
the specified property: the representative square for every admissible pair of
smooth models and the value in every qualifying unitary chart. It also proves
surjectivity, the depth-\(s\) kernel and uniqueness. The proof splits on whether
\(2a\) is a relative root.

## Roots without a doubled root

`exists_moyPrasadRootHom_of_nonmultipliable`, in
`Langlands.Geometry.Building.KPMoyPrasadAdditiveRootComparison`, treats this case.
The models of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.2 give
vector coordinates on the group and on its tangent space, in which the depth
subgroups and their Lie lattices correspond. Evaluation of the congruence comparison
in the vector model gives the same coordinate class. The congruence shift of
Proposition C.5.1 supplies an admissible pair of models, whose comparison determines
the map on every point of the block.

## Multipliable roots

`exists_moyPrasadUnitaryChart` supplies a qualifying unitary chart `Q`, and
`exists_moyPrasadRootHom_on_products` constructs a comparison \(\varphi\) from the
intrinsic Lie coordinates \(\theta_V\) of weight \(a\) and \(\theta_W\) of weight
\(2a\) (`moyPrasadDoubleVectorLie`). Thus \(\varphi\) sends a product \(vw\), with \(v\)
in the depth-\(r\) filtration of \(a\) and \(w\) in that of \(2a\), to the class of
\(\theta_V(v)+\theta_W(w)\). It is surjective with kernel the depth-\(s\) block.

- **The value in every unitary chart.** For any qualifying chart `Q'` and unitary
  parameter \(p=(u,v)\) whose point lies in the depth-\(r\) block,
  `moyPrasadLieValue_eq_sum` writes the point as such a product. It writes the
  corrected unitary value `Q'.moyPrasadLieValue` of \(p\) as
  \(\theta_V(v)+\theta_W(w)\). The correction is that of (C.4.1) and Lemma C.4.2: the
  central part has parameter \(v-\lambda u\sigma(u)\).
- **The representative square.** The two Lie lattices of an admissible pair `D` have
  the required ambient images by `MoyPrasadRootCongruenceData.lie_images`. For the
  square, `exists_blockModel_congruence_representative` gives the canonical unitary
  block model at the real starting depth \(r-n\), where \(n\) is the congruence level
  of `D`. It is smooth, its integral points map onto the depth-\((r-n)\) block, and
  each congruence point \(g\) has a representative of its comparison class whose
  ambient value is the corrected unitary value of \(g\).
  `MoyPrasadRootCongruenceData.commutes_of_model_evaluation` transports this
  representative to the supplied source model, which has the same integral-point
  image. The two values agree because \(\varphi\) takes the corrected unitary values.
  The private lemmas `exists_unitaryCongruenceModel`,
  `rootComparison_congruent_of_model` and `rootComparison_congruent_of_chart` carry
  out these steps. The construction works at every real starting depth, so it covers
  every supplied pair of models in the stated depth range.
- **Uniqueness.** By `exists_parameterPoint_of_mem`, every point of the depth-\(r\)
  block is the point of a unitary parameter of `Q`. Any comparison with the specified
  property takes the corrected unitary value there, as \(\varphi\) does, so it equals
  \(\varphi\).

`exists_moyPrasadRootHom_of_multipliable` states existence and uniqueness in this case.
`moyPrasadRootHom_apply_of_multipliable` gives the value formula for an arbitrary
comparison \(\rho\) with the specified property. There is a block vector coordinate
\(\theta_V\) such that \(\rho\) sends every product \(vw\) as above to the class of
\(\theta_V(v)+\theta_W(w)\). It follows from uniqueness and the formula for
\(\varphi\), both proved in the private lemma
`exists_moyPrasadRootHom_of_multipliable_aux`.
