# The quadratic Hasse kernel in type E7

`numberFieldTypeE7QuadraticHasse` proves
`NumberFieldTypeE7QuadraticHasseStatement` in every universe `u`. Let `G` be an
affine, locally finite-type, simply connected, absolutely almost simple group
over a number field `F`, with Tits index vertices numbered by
`e : d.Vertex ≃ Fin 7` so that the Cartan matrix is `CartanMatrix.E 7`. Suppose
that `G` becomes quasi-split over a field `L` with `finrank F L = 2`. Then every
cocycle `ξ` of `G` on the cover `Spec L → Spec F` that is trivial after pullback
to every completion of `F` (`ξ.LocallyTrivial`) is trivial.

The module splits the proof into two steps.

`numberFieldTypeE7QuadraticHasse_of_anisotropicToralKernel` derives the
statement from `NumberFieldQuadraticAnisotropicToralKernelStatement.{u}`. For
the given `L/F`, degree two implies finite dimensionality and provides
`Algebra.IsQuadraticExtension F L`. Separability in characteristic zero gives
`IsGalois F L`. The numbering `e` transports every Cartan-preserving
permutation of the Tits index vertices to a map preserving `CartanMatrix.E 7`.
The theorem `Langlands.CartanE7Root.rigid` fixes every vertex of the
transported map, so the original permutation is the identity.

The given `ξ.LocallyTrivial` supplies triviality on the full pullback cover at
each real place. With this and Cartan rigidity,
`numberFieldQuadraticQuasiSplitToralReduction` furnishes a maximal torus
`i : T.toGrp ⟶ G` that is anisotropic over `F` and split by `L`, and a
real-place-trivial cocycle `η` on the same cover with `ξ.Cohomologous (η.map i)`.
Anisotropic toral vanishing uses simple connectivity of `G` to trivialize
`η.map i`. The lemma `Cocycle.IsTrivial.of_cohomologous` transfers this
triviality to `ξ`.

`numberFieldTypeE7QuadraticHasse` then applies this reduction to
`numberFieldQuadraticAnisotropicToralKernel`, which proves
`NumberFieldQuadraticAnisotropicToralKernelStatement`.

The toral argument comes from V. Platonov and A. Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, printed p. 386, using Lemmas 6.17 and 6.28.
The anisotropic toral kernel supplies the last step by the rank-one route
described in the [note on the type `A_7` subsystem](../../../notes/errata/platonov-rapinchuk-1994-e7-a7-subgroup.md).
