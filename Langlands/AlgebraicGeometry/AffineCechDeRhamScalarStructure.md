# Scalar comparison of degree-one function cohomology

The semilinear `scalarPullStructureH1` map for a commutative `R`-algebra
`T` pulls the functions in a degree-one Čech cocycle back to the inverse-image
charts of the actual scalar extension. The cochain compatibility with the
Čech differential sends function cocycles to function cocycles and boundaries
to boundaries. On a cocycle class the resulting map is the class of its
componentwise section pullback.

`scalarStructureH1Map` is its linear extension to the tensor product over
`R`. On a pure tensor it multiplies the pulled-back class by the scalar in `T`.
