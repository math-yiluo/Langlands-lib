# Smoothness and adelic openness of norm-multiplier maps

`smooth_of_surjective_affineHom_charZero` proves smoothness of a surjective
homomorphism of affine finite-type group schemes over a characteristic-zero
field. Cartier smoothness makes the target reduced and the kernel smooth over
the field. Dominance gives flatness by `DominantHomFlat.flat_of_isDominant`.
The pullback of the homomorphism along itself is a projection from the product
of the source with the kernel. This projection is smooth by base change, and
smoothness descends along the surjective flat quasi-compact homomorphism.

The rational norm-multiplier homomorphisms for the original involution and the
hermitian twist are surjective by `restrictedNormMultiplierHom_surjective`.
The characteristic-zero argument therefore gives smoothness of both
homomorphisms. Their scheme kernels are named
`rationalSpecialUnitaryGroupScheme` and `rationalTwistSpecialUnitaryGroupScheme`.
They impose multiplier one and reduced norm one.

`isOpenMap_of_smooth_surjective_geometricallyConnected` transports the
number-field case of Conrad's Theorem 4.5 in *Weil and Grothendieck approaches
to adelic points* to `AdelicGroupPoints.map`. The proof chooses finite-type
spreads for the two affine schemes and rewrites their adelic topologies using
`numberFieldSpreadAffineTopology`. The homeomorphisms
`affinePointsRingPointHomeomorph` identify the resulting topological spaces with
the actual affine group points and commute with postcomposition. The two
norm-multiplier openness theorems use this comparison and
`geometricallyConnected_of_geometricallyConnected_kernel`. Each assumes
geometric connectedness of its special unitary kernel.
