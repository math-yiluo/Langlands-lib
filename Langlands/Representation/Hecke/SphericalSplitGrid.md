# Affine roots of a split group at a special point

`split_grid` proves `RootGrid` for a valuation building with a split
maximal torus, a nonempty relative root system, an affine root system
allowing rank zero, and a special point $x$.

The identification of derivative roots with relative roots follows from
absence of double roots. Injectivity of character evaluation shows that the
derivative system also has no double roots, hence is reduced. By specialness,
for each derivative there is a vanishing root with parallel wall. The
derivatives are proportional by equality of kernels, as one sees by
subtracting the appropriate multiple of a coroot from each vector.
Reducedness and stability under negation give a vanishing root with the
specified derivative.

In particular each root group has an element of value zero at $x$.
The parametrization `root_line` then identifies the finite values with
the orders of nonzero field elements. The normalized valuation has exactly
the integers as these orders. By `jump_iff` these are precisely the levels
at $x$ that give affine roots, since all jumps are ordinary roots in this
reduced setting.
