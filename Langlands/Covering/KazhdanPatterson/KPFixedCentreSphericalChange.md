# Spherical convolution of a full product at an unchanged level

`kpCornerConvolution` convolves a local factor on the left with an element of the Hecke corner for a compact open subgroup $J$. This allows full central averages as factors. For a left $J$-invariant factor the corner unit leaves it unchanged by integration over $J$ with normalized Haar measure (`kpCornerConvolution_one`).

Work with a continuous surjection from the restricted product, a global representation by isometries with continuous orbits, trivial on the prescribed central subgroup, and the Haar measures and discreteness condition of `HasKPTestProduct.action`. Suppose the full product at a place $i$ has a left $J$-invariant factor. Then `HasKPTestProduct.invariant_unit` shows that the image of the integrated cutoff operator is fixed by the inserted corner unit, using the convolution identity at that place.

Suppose occurrences of an admissible representation $\rho$ at $i$ separate operators, and $\dim\rho^J\le 1$. Every endomorphism of this fixed space equals its trace times the identity, including in dimension zero. By `kpCornerOperator_level` the kernel of the local action acts by zero under insertion. Hence `kpInsertedOperator_spherical` identifies the inserted action of a corner element $a$ with $\Theta_\rho(a)$ times the inserted unit.

* In dimension zero, `HasKPTestProduct.zero_of_no_fixed` gives vanishing of the entire integrated operator without a trace-class assumption. `HasKPTraceValue.zero_of_no_fixed` gives vanishing of the trace value.
* In either dimension, `isKPTraceChange_spherical` gives the replacement law with multiplier $\Theta_\rho(a)$ for left convolution by $a$. The translated representative realizes the modified product and the inserted operator composed with the initial trace-class operator remains trace class. The law can be iterated at finitely many places by `HasKPTraceValue.finite`.
