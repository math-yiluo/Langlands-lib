# Extension coordinates in a completed tensor product

Fix a basis `a` of the cyclic extension $L/k$ in the unitary comparison.
For any module $N$ over $F=k_v$, `IntegralBasis.slice` applies one of the
coordinates of the extended basis to the first factor of
$(F\otimes_k L)\otimes_F N$. The definitions and coordinate formulas
work for arbitrary extensions with the indicated bases.

`slice_repr` relates this projection to the coordinates of an algebra after
scalar extension. For $N=F\otimes_k M$, `combine` identifies the result of
extending both fields with $F\otimes_k (L\otimes_k M)$. On elementary
tensors the tensor basis coordinates equal the $M$-basis coordinates of
the projections, so this holds by additivity for every input (`combine_repr`).

For number fields `eventually_compactPowers` transports compact powers
through the product decomposition of the completed algebra. Both directions
are continuous for the module topology. The powers criterion on each
completion and `eventually_finiteTensorMap_iff` then give the basis lattice
at almost every place.

If $L\otimes_k M$ is a field and both bases are finite, `eventually_slices`
applies this criterion to the tensor basis of that number field. It follows
that at almost all $v$, an element of the extended centre has compact powers
exactly when each projection is integral at every place of $M$ above $v$.
This is the coefficient test for extending an integral matrix chart.
