# The continued standard operator intertwines right translation

`ImaginaryAction.intertwine` compares the [imaginary inducing actions](AdelicImaginaryInducedAction.md)
on two inducing spaces for Weyl-conjugate data. Write $T(a)$ for the
standard operator at the source coordinate $a$, $\nu$ for the corresponding
real parameter, and $w\nu$ for its Weyl image. For every $g$ and every
vector $x$ the result is
$$
T(a)\rho_\nu(g)x=\sigma_{w\nu}(g)T(a)x.
$$
This is a consequence of the Library's continuation condition on the operator.
The argument uses the whole imaginary axis, including parameters on walls.

First, `eq_sum` identifies the vector represented by a finite sum of forms
using uniqueness of restriction representatives. By linearity of the
Bochner integral and the averaging identity for a single form, `average_sum`
represents its test average by the corresponding sum of induced convolutions.

For a vector represented by a form, `intertwine_average` expands the standard
operator on that form and on the terms of the finite expansion of its test
convolution. `continuedIntertwining_integral_translate` compares the resulting
expressions. Uniqueness of the represented vector gives equality of the two
averages. As the operator is continuous linear it can pass through the
integral. Now the difference of the two continuous orbits has zero average
against every continuous compactly supported test that is left
$K_\infty$-finite and left invariant under some open subgroup at the finite places.
`zero_of_averages` gives equality at each group element, and `ext_on_forms`
extends the equality of continuous linear maps to the completed space.
