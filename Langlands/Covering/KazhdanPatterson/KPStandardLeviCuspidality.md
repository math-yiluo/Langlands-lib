# Cuspidality in block and standard-root coordinates

`kpLeviRefinementOfSubset` associates a refinement of a block shape to a
subset of its Levi roots. Passing to cuts reverses inclusion of root
subsets, and the refinement-to-cuts equivalence identifies its flattening
with the shape of the smaller subset. A strict subset adds a cut. If its
refined parabolic were the full Levi, the refinement would have one block
per original block and the flattening would have the original number of
cuts.

The relative lifted radical of this refinement is the same subgroup as the
lifted radical used by normalized Jacquet restriction in the standard
Levi family. The quotient for the trivial localization character is the
ordinary coinvariant quotient, and normalization leaves its vector space
intact. Thus `IsKPLeviQuasicuspidal` gives `IsKPStandardCuspidal` after the
block and root identifications.

A lifted unipotent radical projects to determinant one. Consequently a
real determinant-norm twist acts trivially there, and the twist leaves
its coinvariant quotient unchanged. The ascending cuspidal word of a
segment is built from such twists of the base representation. These
comparisons use the normalized Jacquet functor and determinant twist in
Kaplan, Lapid and Zou, §§5.1 and 7.
