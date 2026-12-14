# A periodic lattice of comparisons

`integralPart R f` selects the parameters whose coordinates under `f` lie
in the image of the coefficient ring `R`. Over its fraction field, finitely
many coordinates suffice for this submodule to span, by clearing a common
denominator. When the coordinates separate parameters and `R` is Noetherian,
the submodule is finite by injection into the finite product of copies of `R`.

For `Comparison.space` use evaluations on two bases. These coordinates are
injective by linearity in each argument. Integrality is equivalent to taking
integral values on the entire lattice spanned by the second basis, with the
first argument restricted to the first basis.

`Comparison.periodic` assumes that inverse scalar Frobenius preserves and
reflects integrality, that `π` is invertible, and that `Fʳ` and `π` have the
same image on the second lattice. Whenever `Fʳ z = π w`, the period iterate
of the comparison operator evaluated at `x,z` is inverse scalar Frobenius
iterated `r` times on the original value at `x,w`. Equality of the images
therefore gives both implications for integrality, and surjectivity of the
operator gives equality of the lattices after iteration.
