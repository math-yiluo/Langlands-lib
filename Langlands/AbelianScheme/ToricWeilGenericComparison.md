# The self-product comparison and the finite Weil pairing

For a homomorphism from an abelian scheme to its dual, take the pullback of
the Poincaré line bundle to the self-product, with the parameter first. The
proof pulls a comparison of the two multiplication pullbacks back along the
slice at the parameter point. The parameter-unit axis supplies the frame of
the resulting multiplication pullback. This is the finite-point comparison
used in SGA 7 I, Exposé IX, 2.4 a).

The second projection from the Poincaré family over the base point identifies
it with the slice on the self-product. The actual dual-point family is the
pullback of that slice, up to the canonical parameter-pullback isomorphism.
Transport of the frame through these identifications preserves the comparison
at the unit and the torsion point. Applying `finiteWeilValue_unit_eq_pointComparison`
then identifies the scalar with the underlying unit of `finiteWeilLevelBilinearMap`.
