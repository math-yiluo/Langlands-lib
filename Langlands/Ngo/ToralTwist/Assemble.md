# Descent of weighted Kostant charts

`Langlands.Ngo.toralTwistLinearization_of_split` reduces weighted
linearization in arbitrary outer frames to `ChevalleyRestrictionStatement`
and `KostantCoordinatesStatement`. The construction models the passage from
homogeneous split coordinates to a twist by pinning-preserving automorphisms
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), [§§1.2–1.3, pp. 10–11](https://doi.org/10.1007/s10240-010-0026-7).

Choose the characteristic morphism coming from the Chevalley restriction
isomorphism. Existence of toral dilation allows application of the split
coordinate theorem with this morphism. `ToralTwist.kostantCharts` gives the
resulting coordinates and the representation on each degree. `component`
packages a column in that degree with its restriction and transformation laws.
Applying `GradeDescent.piece_exists` to each column produces the module sheaves
and universal sections.

`eval_frame` computes the sections in an outer frame. Here evaluation is the
composite of the coordinate equivalence and the product of the column-to-section
equivalences. `GradeDescent.evaluate_bijective` therefore gives a bijection on
all tests. Pullback of the universal sections gives naturality. To prove
`eval_homogeneous`, pass to tests with an outer frame, commute dilation with
restriction and apply the split homogeneity law. The column-to-section map
commutes with scalar multiplication, and pullback takes a power of a unit to
the same power of its image. The ranks come from the descended free modules.
The weights are positive by `kostantWeight_pos`.

Finally, `descend` uses the linear lift of every outer frame to give the
specified free trivialization. On an affine test, expand the evaluated section
in that basis. The coefficients are the original coordinates transported by
the inverse of the global sections isomorphism for the spectrum. The identity
lift commutes with pullback, so `Cocycle.map_vector` identifies the basis
vectors with the pullbacks of the vectors in the original frame. This proves
the required `Linearization.coordinates` equality for the same characteristic
morphism used to construct the charts.
