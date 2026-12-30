# The norm criterion over a C₁ field

`surjective_norm_of_quasiAlgClosed` derives surjectivity of the norm on units of a finite extension $L/K$ directly from `IsQuasiAlgClosed K`. It uses the determinant description of the norm, as in the argument for `IsQuasiAlgClosed.of_finiteDimensional` in `WeilConjectures.FieldTheory.Cr`.

Choose a basis $b_i$ of $L/K$ of size $n$. The matrix of multiplication by $z=\sum_i y_i b_i$ has linear entries over $K$. Its determinant is homogeneous of degree $n$ and evaluates to $N_{L/K}(z)$. For a unit $a$ of $K$, subtract $a t^n$ using one more variable. The C₁ property gives a nonzero vector where this form vanishes. If $t=0$, the vanishing norm forces $z=0$, so every basis coordinate vanishes as well. Thus $t\ne0$ and $z/t$ has norm $a$.

`hasDimensionLEOne_of_quasiAlgClosed` applies this to the upper field extension in `HasDimensionLEOne`. Its base field is C₁ by the finite extension theorem. This supplies the input to torus cocycle vanishing over curve function fields.
