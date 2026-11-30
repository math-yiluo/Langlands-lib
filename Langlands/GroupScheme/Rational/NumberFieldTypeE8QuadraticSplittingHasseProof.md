# The real-place step of the Hasse principle in type E₈

`numberFieldTypeE8QuadraticSplittingHasse` proves
`NumberFieldTypeE8QuadraticSplittingHasseStatement` in every universe `u`. Let `G`
be a simply connected, absolutely almost-simple group of type `E_8` over a number
field `F`. Let `L/F` be a totally complex quadratic extension such that `G_L` is
quasi-split and every cocycle of `G_L` on a finite Galois cover of `L` is trivial.
Then every locally trivial cocycle of `G` on a finite Galois cover of `F` is
trivial.

## Proof

Since `F` has characteristic zero, `L/F` is finite Galois of degree two.

**Rigidity of the Tits data.** Conjugating a Cartan-preserving vertex permutation
by the numbering `e` gives a permutation of `Fin 8` preserving `CartanMatrix.E 8`.
The theorem `CartanENumbering.rigid_eight` fixes each vertex. Injectivity of `e`
then gives the rigidity condition on the Tits data (the private lemma
`cartan_perm_eq_refl_of_typeE8`).

**The quadratic cover.** Let `θ` be a locally trivial cocycle on the quadratic
cover. Restricting its local triviality to the real places gives the real-place
hypothesis of `numberFieldQuadraticQuasiSplitToralReduction`. With the rigidity
condition and the quasi-splitness of `G_L`, that theorem gives three things:

* a maximal torus `T` of `G`, split over `L` and anisotropic over `F`;
* a cocycle of `T` that is trivial at every real place;
* a proof that the image of this cocycle in `G` is cohomologous to `θ`.

`numberFieldQuadraticAnisotropicToralKernel` makes that image trivial.
`Cocycle.IsTrivial.of_cohomologous` transfers the triviality to `θ`.

**Arbitrary finite Galois covers.** Let `ξ` be a locally trivial cocycle on a
finite Galois cover `M/F`. `TypeE6HasseReduction.exists_common_galois` gives a
common finite Galois extension `N/F` with embeddings of `M` and `L`. These give
scalar towers through `M` and `L`, and `N/L` is finite Galois. The assumed
vanishing for `G_L` applies to the refinement of the base change of `ξ` to this
cover. `GaloisCocycle.isTrivial_baseChange_of_scalarExtension` then gives
triviality on the full pullback cover over `L`. The kernel statement for the
quadratic cover, proved in the previous step, and
`Cocycle.isTrivial_of_baseChange_isTrivial_of_kernel` then give the triviality of
`ξ` on its original cover.

## Sources

The route follows Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994): §6.8, printed p. 386, and Lemmas 6.17 and 6.28, printed pp. 329–330 and
369–370. This module carries out the inflation–restriction step. The
opposite-Borel step of the toral reduction is in
`numberFieldQuadraticQuasiSplitToralReduction`. The componentwise rank-one step
is in `numberFieldQuadraticAnisotropicToralKernel`; the modules
`NumberFieldQuadraticAnisotropicToralKernel` and
`NumberFieldQuadraticAnisotropicToralKernelProof` explain it.
