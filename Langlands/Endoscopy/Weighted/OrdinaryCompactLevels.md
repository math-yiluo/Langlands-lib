# Ordinary compact levels over all places

At an `OrdinaryPlace` let $K$ be the common kernel of the absolute values
of the rational characters of the chart torus. `compact_map` identifies
its image under diagonal extension with the compact level of the cyclic
chart. If $K$ lies in the rational ambient level, its diagonal image maps
to the Frobenius-fixed integral subgroup of the ambient cycle. Indeed
`diagonal_level` gives integrality, and the return action fixes the extended
points by `cycle_fixed_iff`.

## Restricted product

For varying ordinary places, `compactAdeles` is the subgroup of rational
adeles lying in these kernels at every place. `compact_image` shows its
image under diagonal extension is the product level inside the completed
restricted product. To see surjectivity onto that subgroup, each component
has a preimage in the local kernel. The tuple is therefore fixed. Descend
it to a rational adele by `extension_range`. Injectivity of each diagonal
map implies that the descended adele lies in the local kernels everywhere.
This proof works with the restricted product on both sides even before
knowing whether the whole unrestricted product of the kernels consists of
adeles.

## Stabilizers and volumes

Assume the local families have standard normalization. `labels` is the
compact multiplicity space of the ordinary cell, taken at constant
coefficient one. Its cardinality equals the volume of the cell for any
choice of class coefficients by the volume formula for `localLabels`.
The stabilizer is unchanged by the translation normalizing the chosen
orbit representative. Thus `label` identifies these labels with the
quotient of the cyclic compact by the stabilizer, using
`indexedCycleLabels`. The cyclic chart also gives containment of the
stabilizer and finiteness of its index.

Suppose further that at almost all places $K$ lies in the rational ambient
level and that the matching index type for the given twist is finite.
`levels` then supplies a common finite exceptional set and the level
conditions on every enlargement. It applies `OrbitFamily.exists_levels`
using the fixed integral containment above, since normalization leaves the
embedding unchanged.
