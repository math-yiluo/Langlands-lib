# Valuation coordinates on a split root line

For a local valuation building with split maximal torus, each relative root
has no double, by reducedness of the split root datum. The split root
parametrization of `SplitRootLineValue` realizes the entire root group and
identifies the value at a given apartment point with the additive order plus
a real constant. If some root group point has value zero, scaling the field
coordinate by its nonzero parameter cancels this constant. `root_line` gives
the resulting injective homomorphism from the additive field group, with
range the root group and valuation exactly the normalized additive order.

For an affine functional with the given derivative, `jump_iff` detects the
difference between the weak and strict root groups by attainment of equality
in the defining valuation inequality. At a zero of the affine root this
provides a root group point of value zero. In the rescaled coordinate, the
two groups are the images of the nonnegative and positive order subgroups.
Their relative index is preserved by the embedding. Thus `jump_index`
identifies every such index with `residueIndex F`, defined as the additive
index of those two subgroups of the field.
