# Integral period frames at trait fixed points

For a tuple fixed by the geometric Frobenius correspondence, `traitTuple` writes the base map as the spectrum of `traitReduction`. The abelian scheme, dual, polarization and order action stay unchanged. `traitReduction_spec` transports the determinant condition.

`traitTupleFrame` assumes a positive iterate, a geometric chart at the unramified prime, the Harris place determined by the distinguished embedding, a hyperspecial level and a finite Dieudonné source with coherent duality. It constructs a `TupleFrame` for the tuple's rational Frobenius over a Frobenius extension of degree the residue degree times the iterate. This provides a virtual point, the comparison with the polarized realization and integral coordinates on the descended dual space.

The proof uses `exists_traitReduction` to match reduction on the ring of integers. Algebraicity over the prime field follows by transitivity through the finite closed residue field. `VirtualTwist.exists_periodBasis` gives an integral basis for the period equation. The identities `traitVirtualTwist_frobenius` and `virtualMultiplier_trait` identify its operator and the polarization multiplier with those of the fixed tuple. These supply the inputs to `coherentTupleFrame`, using a chart for the completed order.
