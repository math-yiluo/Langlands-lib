# Stable support geometry from geometric cap fibres

This conditional reduction connects the local freeness argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.7.2–7.7.5 to the stable support argument of §7.8 used in §8.8.

## Geometric hypotheses

`PerverseAction.HasStableGeometricCaps` uses the geometric total `A` of a perverse action. It asks for one derived cap morphism `H ⊗ A ⟶ A` equivariant for the given endomorphisms `φ`, together with an alternating coefficient pairing on the degree minus one ordinary cohomology of `H`. Write `e` for the trivial character average. For every retract `q` with projector `1 - (1 - e^(m+1))^(m+1)` and the stated trivial-character realization, it asks for two inputs.

* At each generic point in the test open of a support meeting that open, `HasGeometricCapFiber` supplies the neutral ranks and pairing, a cap neighbourhood, and a product model with a quotient by the radical.
* `HasSimpleColumnTests` gives local charts and weight comparisons for strictly nested meeting supports. The normalization uses the dimension of the closure on the entire local spectrum. The endomorphism test and the normalized perverse boundary tests on simple retracts are explicit.

This formulation uses ambient generic points on both supports. In §7.7.2 Ngô takes a geometric point over a finite-field point on the smaller stratum and then works with a local generic point for the larger one. Existence of the generic product lifts and the local tests here, including any necessary control of local branches, remains a hypothesis.

## Proof

`HasWeightedGenericColumns.ambient` chooses product quotients at the generic points of the support parameters. Invariance under extension and the geometric neutral ranks give the prescribed dimensions and Tate coordinates. The two projections used for weights and products have the same kernel by uniqueness of the radical. Thus `HasWeightedAffineModel.changeProjection` transfers the weight comparison to the product coordinates. Equivariant exterior-algebra actions from the product models and the strict local cap comparison give `PointedCapTransport.of_germs` its hypotheses, including affine vanishing for the projected generic block.

`HasWeightedGenericColumns.pointed` uses just the projector of the retract as an endomorphism of the total. Its commutation with the cap action allows freeness to pass to the induced action by `freeInducedAction_of_projector` and the assumed product and lifting statements.

`PerverseAction.hasStableSupportGeometry_of_geometricCaps` assumes the proper model with smooth source, fibre bound, dimension and good-open data, defect loci and extension invariance. It takes the filtered and split perverse data, a retract from the geometric proper image, reflection, compatible perverse and ordinary actions and the fibre orbit trace. It also takes the stated ceiling, splitting, geometry, strict local cap, cap row, filtration, product, retract lift and length results. For each corrected retract, smooth purity and splitting give the vanishing steps after composition with the proper-model retract. Split degrees descend to the geometric total. `HasSimpleColumnTests.weighted` gives the preceding weighted hypothesis, and `corrected_capEnd` proves commutation with the corrected projector. This supplies the pointed cap input of `hasStableSupportGeometry_of_caps` and proves `HasStableSupportGeometry` under these assumptions.
