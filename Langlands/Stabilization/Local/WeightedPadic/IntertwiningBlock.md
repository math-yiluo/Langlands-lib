# The continued operator on a fixed block

Apply the continued intertwiner to the twisted section of a fixed vector.
Equivariance keeps the output fixed by the same level everywhere on the
regular set. Untwisting it therefore gives a vector in the target block.
The compact-picture identity says that the whole numerator on the packed
input equals the packed output multiplied by the denominator. On the
starting region the integral formula and the quotient comparison identify
the scaled output with the weak integral in the chart.

Choose a linear left inverse of the injective target packing map. Compose
the packed input, whole numerator and this left inverse, and multiply by
the measure ratio. This gives `restrict_block` with a continuous linear
map at each parameter because the input block is finite dimensional. It
inherits injectivity at every regular point of injectivity of the whole
numerator. The left inverse is used only on the range of the packing map
at those points.

Every point of the parameter group comes from a Levi element. Evaluating
its pulled-back character gives the monomial indexed by that element's
height. Hence the finite regular expansions of the whole numerator on
individual vectors pull back to finite Laurent expansions, preserved by
the fixed linear maps above.
