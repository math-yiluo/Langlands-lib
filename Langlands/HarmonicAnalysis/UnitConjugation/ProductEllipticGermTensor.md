# Coordinate functionals on finite sums of product tests

`sum_prod_functionals_eq_of_rectangular_tail` is the linear-algebra step of
iterating the one-factor elliptic germ comparison on a finite product. It
works with two families of complex modules, a sequence of functionals and an
evaluation functional on each module, and a comparison scalar for each pair
of coordinates. Each single-coordinate comparison is required only when the
sequence of functional values agrees eventually.

The proof inducts over the set of coordinates where evaluation has replaced
the sequence. At each step, the functionals already selected in every other
coordinate are fixed. Their products are absorbed into the coefficients of two
finite linear combinations in the coordinate being changed. For all sufficiently
large parameters in that coordinate, the induction hypothesis compares the
values of those linear combinations. The single-coordinate premise then
compares their evaluations and adds its comparison scalar to the product.
The empty set starts with the supplied rectangular tail, and the full set
gives the formula for the evaluations.
