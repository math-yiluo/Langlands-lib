# Pure tensor detection inside a given support

Suppose a complex linear functional on Schwartz–Bruhat functions of a finite product of
Hausdorff spaces is nonzero on a test `f`. The proposition
`SchwartzBruhatLocalizedTensorStatement` gives a pure tensor on which the functional is
nonzero and whose support is contained in the support of `f`.

For a binary product, `exists_rectangle_expansion` decomposes `f` over disjoint compact
clopen rectangles contained in its support. Linearity forces the functional to be nonzero
on one characteristic function of a rectangle. Its characteristic function is the external
product of the two coordinate indicators by `characteristic_prod`.

`schwartzBruhatLocalizedTensor` uses induction on the finite index set. After separating one
coordinate, fix the first indicator and apply induction to the resulting functional on tests
of the remaining product. This shrinks the support in the remaining coordinates and
preserves nonvanishing of the functional: the pure tensor obtained is again one on which the
functional is nonzero, though the value of the functional on it may differ from its value on
the earlier rectangle. The empty product has a single point.
