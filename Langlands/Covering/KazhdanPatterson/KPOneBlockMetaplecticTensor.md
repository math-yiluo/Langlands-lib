# A genuine representation as a metaplectic tensor product along one block

`IsGenuineMetaplecticTensorProduct` (module `GenuineMetaplecticTensorProduct`) defines the metaplectic tensor product of genuine representations of the blocks of a covered Levi. This module treats a Levi with a single block, which is the whole cover. There an irreducible genuine representation is a metaplectic tensor product of itself. This degenerate case of the definition is internal to the Library. In the refined-cover tensor results (module `RefinedCoveredTensorQuotient`) it supplies the hypothesis on the inner Jacquet module of a block of the coarse Levi that is not refined.

## The one-block shape

- `CuspidalSupport.LeviAdmissibility.oneBlock s hs`: the block shape of rank \(s > 0\) with one block. Its size function is the constant function \(s\), so its block covers are definitionally the cover of rank \(s\).
- `Langlands.Classification.QuotientHom.oneBlock_leviEmbedding`: its Levi embedding sends a one-entry tuple to that entry.
- `kpRootShape_univ_eq_oneBlockShape`: the root shape of the full set of simple roots is `CuspidalSupport.LeviAdmissibility.oneBlock s hs`. That shape has no cuts (`kpRootShape_cuts`, `cuts_card`), so it has one block, of size \(s\) (`singleBlock_size`).
- `kpShapeLeviEquiv_symm_val`: the inverse of `kpShapeLeviEquiv σ D I hB` is the identity on elements of the cover.

## Jacquet restriction along one block

The cover is \(\sigma = \kappa_0 \cdot c_{H,c}\), the cocycle `κ₀.pointwiseMul (determinantTwist H c)` of rank \(s\), with local splitting `D`.

- `oneBlockJacquetIso`: for a genuine representation \(\pi\), the normalized Jacquet module `(kpNormalizedJacquet σ D hn ε (CuspidalSupport.LeviAdmissibility.oneBlock s hs)).obj π` is isomorphic to \(\pi\) pulled back to the one-block covered Levi along the identification of that Levi with the whole cover. The isomorphism composes `kpNormalizedJacquetShapeIso` (for the full root set and `kpRootShape_univ_eq_oneBlockShape`) with `kpLeviJacquet_identityIso`.
- `oneBlockJacquetIso_hom_apply`, `oneBlockJacquetIso_inv_apply`: both directions intertwine the action of an element \(x\) of the one-block covered Levi on the Jacquet module with \(\pi(x)\).

## The tensor statement

Let \(m\) be a comparison of `blockLeviCocycle (CuspidalSupport.LeviAdmissibility.oneBlock s hs) (fun _ => κ₀) H c` with \(\sigma\) along the Levi embedding, with comparison cochain identically \(1\).

- `oneBlock_powerPresentation_val`: the ambient power presentation `localAmbientPowerPresentation` sends a one-entry tuple \(y\) of determinant-power block elements to the element \(y_0\) of the cover (`localAmbientPowerPresentation_val`, the cochain hypothesis and `Langlands.Classification.QuotientHom.oneBlock_leviEmbedding`).
- `isGenuineMetaplecticTensorProduct_oneBlockShape`: let \(\pi\) be an irreducible genuine smooth representation of the cover on which the center acts by a character \(\omega\). Then its Jacquet module along `CuspidalSupport.LeviAdmissibility.oneBlock s hs` is a metaplectic tensor product of the one-entry family \((\pi)\) for \(\omega\), with respect to \(m\). Irreducibility and the central character transfer through `oneBlockJacquetIso`. The required nonzero intertwiner from `coveredLeviBlockPowerTensor` is the identification of the tensor product over a one-point index set with \(\pi\) (`PiTensorProduct.subsingletonEquiv`), followed by the inverse of `oneBlockJacquetIso`. It intertwines by `coveredLeviBlockPowerTensor_apply` and `oneBlock_powerPresentation_val`.
- `isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape`: the same statement for a family `K` of cocycles in all ranks with local splittings `D s`. Here the shape is any `S'` equal to `CuspidalSupport.LeviAdmissibility.oneBlock s hs`, the factor family is any `α` heterogeneously equal to the constant family `fun _ : Fin 1 => π`, and the comparison cochain is identically \(1\). This is the form of the inner hypothesis `hInner` of `exists_refinedCoveredInduction_tensor_embedding` for an unrefined block.
