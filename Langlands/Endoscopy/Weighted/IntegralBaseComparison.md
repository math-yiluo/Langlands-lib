# Base count comparison via integral centralizer cocycles

This is a sufficient criterion for the exponent-zero base comparison in Halleck-Dubé, Lemma 16.20, pp. 158–159. It treats the two Levi counts before the discriminant factors. The geometric transitivity and equality of integral centralizer subgroups are hypotheses.

For an ordinary chart $A$ and a toral Levi model $N$, `integralIndices` is the image in the cocharacter coinvariants of the torus cohomology classes represented by unramified cocycles with values in the integral centralizer subgroup. Assuming `UnramifiedIntegralOrbit`, `image_index_baseSupport` computes exactly this set by applying the ordinary index to the support. `card_baseSupport` then uses injectivity of the ordinary index for the normalized family.

`countTransfer_of_integralOrbits` applies this description to the original chart and the reparametrized inducing chart `inducedChart`. The two charts use the same torus and duality map. Identical integral centralizer subgroups give identical index sets. Every supported original class therefore matches an inducing class, so `local_character_of_inducedChart` gives character value one. The two counts are now the same product of the support cardinality and the torus position count by `baseCount_eq_positionCount`. This argument allows several contributing classes.

For nonvanishing, `hasIntegralCoset_of_integral` uses a rational transporter from the base point to its distinguished endpoint. Its image in the ambient group carries the endpoint back to the lattice under the inverse action. The inducing base point is integral by hypothesis, so `stableCount_ne_zero_iff` applies using the specified finite order of the inducing root product and the invariant frame.
