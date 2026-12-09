# Descent of a normalized family from a convergence chamber

`normalizedHolomorphicAt_of_chamberComparison` formalizes the continuation step
in the restriction to images used by Mœglin and Waldspurger in §I.8 of
[*Le spectre résiduel de GL(n)*](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/).
It takes a comparison with the coarse unnormalized standard intertwiner on an
open set and an embedding of the coarse target that is fixed in the compact
picture.

The proof intersects the comparison set with the regular locus of the given
family. This intersection is nonempty by the identity principle and regularity
at the parameter of interest. Clearing denominators on the intersection yields
image inclusion because the normalizing numerator there is nonzero.
`RationalFamily.range_num_le_of_isOpen` continues this inclusion, and
`RationalFamily.exists_imageDescent` constructs the descended family with the
same denominator. The identity principle for scalar-weighted numerators
continues the normalization identity to every parameter. The embedding then
transfers the nonzero value to the descended family, and
`IsNormalizedValue.unique` gives nonvanishing for every regular presentation.
