# Étale central product reduction

`RationalLie.coverReduction_proof` proves `RationalLie.CoverReductionStatement`. The construction uses one relative central torus for the supplied ambient model and the given extension of the simply connected derived cover. It therefore works simultaneously for all choices of orbit representatives. The equality describing the preimage of the ambient integral subgroup is unnecessary for this construction. Compatibility of the given morphism of models already suffices.

## The product and its differential

`IntegralIsogeny.exists_torus` constructs the generic central torus $T$, its integral model and the two product isogenies. On the generic fibre the torus is a closed central subgroup and the product with the cover is a central isogeny. Over the valuation ring the product with the specified model map is an isogeny by the generic fibre criterion for reductive groups proved in `CoverSpecialIsogeny`.

`CoverDifferential.central_range` identifies the differential of the torus inclusion with the Lie centre using the generic product differential and the vanishing of the centre of the semisimple Lie algebra. The Waldspurger bound gives a residue characteristic larger than the Lie dimension of the covering group. The Weyl group order over an algebraic closure then supplies a kernel exponent prime to the residue characteristic. Flatness of the integral kernel carries the exponent identity from the generic fibre to the model. The resulting étaleness is `cover_product_etale`.

## Integral and residue points

`ModelReduction.ofSmooth` gives all three reductions, with the actual integral subgroups, first congruence subgroups and maps on sections. `CoverProduct.baseChange_isogeny` and `CoverProduct.residue` give the Frobenius-equivariant product on geometric special fibre points. Its two factors are the special fibre maps of the same two model morphisms.

On rational points `CoverProduct.multiply` is the product of the torus inclusion and the given covering map. `CoverProduct.integralFibers` supplies the fibre coordinates and the criterion for reduction to the pair of identities, using the finite étale pullback over each target section and its affine coordinate algebra. These data give the required `CoverReduction`.
