# Difference hyperplanes in the complex interval centre plane

The centre plane is the kernel of the weighted sum of the interval
translations. The weights in the residual calculation are the interval
lengths times the ranks of their inducing blocks. The abstract construction
assumes that the total weight is nonzero, which holds for a nonempty family
of positive weights. Subtracting the weighted mean of the coordinates then
projects a parameter into this kernel and preserves every difference.

The coordinates carry a linear order, and the difference forms are taken for
increasing pairs `(i, j)` with `i < j`. For two distinct increasing pairs, one
endpoint of the first pair lies outside the second. A vector supported on that
endpoint can have first difference one and second difference zero. Projecting
it into the centre plane preserves both values. This proves transversality of
the difference equations within that plane. The restriction to increasing pairs
is necessary, since `(i, j)` and `(j, i)` give the same hyperplane.

`exists_holomorphic_quotient_by_centre_differences` takes a finite set of
increasing pairs with constants `c`, an open subset of the centre plane, and a
holomorphic function vanishing there on each affine hyperplane
`s_i − s_j = c(i, j)`. It divides that function holomorphically by the
product of the equations.

The construction gives the linear geometry of \(X(M)\) and the centre
differences on \(V(p)\) used in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.1, p. 644, and §III.2, pp. 653–656
(`moeglin-waldspurger-1989-residual-spectrum`). It uses the centre differences
after subtracting the fixed centred exponents on the intervals.
