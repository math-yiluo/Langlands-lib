# Smooth integral products for bounded classical matrix parameters

These are conditional product laws for the archimedean normalization of AGIKMS v3, Proposition 1.7.2. They specialize `WallGrading.real_product` and `WallGrading.complex_product` from `ArchimedeanClassicalIntegral` to the adjoint action of a bounded matrix parameter. The auxiliary data of the weight presentations and the group correction are constructed within the proof.

## Wall spectra

For a fixed grading of the two paths, `WallGrading.realAdjoint` and `WallGrading.complexAdjoint` build the wall spectra directly from a bounded parameter. They use `Parameter.toClassical` on the positive weight set at the first vertex. `Parameter.toClassical_compact` gives relatively compact image on each constituent, so the presentations in `ArchimedeanClassicalPresentation` apply. Over the reals the distinguished Weil element is $j$. Over the complex numbers it is $-1$ and the diagram twist is split.

## The two products

The theorems `realAdjoint_product` and `complexAdjoint_product` use a faithful matrix realization in which the three compact representatives have the prescribed monomial matrices. The two signed permutations must be valid for the type. The action tests `BlockAction` on signed coordinate blocks use determinants of the Weil parameter matrices, at $j$ for the split and orthogonal real cases, at $-1$ in the complex Weil subgroup for the real unitary case and at $-1$ for complex groups.

The block comparisons in `ArchimedeanAdjointSigns` identify those determinants with the torus character on the blocks. The weight path supplies the defect cocharacter. Applying `BlockAction.correction` recovers both the group equation and the action of the inverse correction. Over the reals the twist compatibility implies the corresponding alternative of `ClassicalFold.Form`. The smooth product laws then apply with inverse lambda constants in the real case and constant one in the complex case.

The conclusion is `IntegralData.ProductLaw` for the first, transported second and direct pinned integrals. The proofs retain the hypotheses on path realizations, the wall grading, Cartan pairing of the bases, the scale of the character, irreducibility and unitarity, the wall tests for the constructed spectrum and the signed block actions. They do not establish those inputs for arbitrary inducing representations.
