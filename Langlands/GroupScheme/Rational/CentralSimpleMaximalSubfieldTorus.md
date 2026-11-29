# A maximal norm-one torus from a splitting subfield

Let `A` be a finite-dimensional central simple algebra over an infinite
field `K`. Suppose a finite Galois extension `L/K` of degree equal to the
reduced degree of `A` is embedded in `A` and splits it.
`CentralSimpleUnits.CentralSimpleMaximalSubfieldTorusStatement` says that the
actual map from the norm-one torus of `L/K` to the reduced-norm-one group of
`A` makes it a maximal torus, and that it splits over `L`.

The field embedding induces a map on tensor units over every test scheme.
The map is injective on points because the embedded field remains injective
under tensoring over `K`. Over `K` the reduced norm of an embedded field
element is its field norm. Density of rational points of the Weil
restriction identifies the two norm characters. The resulting map between
their kernels is a closed torus inclusion. Over an algebraic closure of
`L`, the group is special linear and the norm-one torus is split with one
fewer dimension than the degree. This attains the full split rank, so the
inclusion is maximal there and over `K`.

The case of a degree-five central division algebra is the norm-one torus
construction used in V. Platonov and A. Rapinchuk, *Algebraic Groups and
Number Theory* (1994), §6.8, printed p. 394.
