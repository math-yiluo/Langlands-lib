# Two-sided adelic translations in row coordinates

Let `A` be a finite-dimensional algebra over a number field `F`, let `G` be
its unit group scheme `FiniteAlgebraUnits.groupScheme` for the scalar basis
`Module.finBasis F A`, and let `B` be the adelic algebra. The map
`adelicUnitEquiv` identifies the adelic points of `G` with the units of `B`.
Elements of `B` are written as rows by `rowCoordinates`, the coefficients in
the scalar basis extended to the adeles.

`adelicRightRegular` is the continuous adelic representation obtained from
`FiniteAlgebraUnits.rightRegularRepresentation` and the general-linear point
homeomorphism. By `adelicRightRegular_val`, its matrix is the matrix of right
multiplication by the inverse algebra unit, acting on coordinate columns.
Taking the inverse transpose gives the row action of right multiplication by
the unit itself. Applying this to the row of `1` shows that the row of the
unit depends continuously on the adelic point (`continuous_adelicUnit_row`).

When `A` is central simple, `reducedNormAbs_pos`, `reducedNormAbs_mul` and
`reducedNormAbs_inv` record that the idelic absolute value of the reduced
norm is a positive multiplicative character.

From here on `A` is also a division algebra, in the form that every nonzero
element is a unit. Write `C` for the adelic reduced-trace Gram
matrix `adelicTraceGram`, which is symmetric because reduced trace is
cyclic. Cyclicity also identifies the transpose of the left multiplication
matrix of an element, multiplied by `C`, with `C` multiplied by its right
multiplication matrix. In the proof, both entries are reduced traces of
cyclic permutations of the same product. It follows that conjugating the
inverse-right-regular matrix by `C` acts on rows by left multiplication by
the inverse unit. Composing with the inverse-transposed right action gives
`adelicTwist x y`. By `row_adelicTwist`, it is the row action of
`z ↦ x⁻¹ z y`, and `continuous_adelicTwist` proves that it is jointly
continuous.

Since `C` is symmetric, its inverse transpose is its inverse. Left and right
multiplication commute, and `adelicTwist_swap` gives

$$
\operatorname{adelicTwist}(y,x)\,C = C\,\iota\bigl(\operatorname{adelicTwist}(x,y)\bigr),
$$

where `ι` is inverse transpose. So `C` intertwines the inverse adjoint of the
twist with the twist in which `x` and `y` are exchanged.

Taking determinants in the left and right multiplication identity and
cancelling the unit determinant of `C` shows that the right multiplication
matrix has determinant equal to the regular norm. With
`CentralSimple.regularNormUnits_eq_pow`, `absDet_adelicRightRegular` gives
the idelic determinant norm `|Nrd(g⁻¹)|^n` of `adelicRightRegular g`, where
`n` is `reducedDegree F A`. The rational matrix `C` has determinant norm one
by the product formula, and `absDet_adelicTwist` gives

$$
\operatorname{absDet}\bigl(\operatorname{adelicTwist}(x,y)\bigr)
  = |\operatorname{Nrd}(x^{-1})|^n\,|\operatorname{Nrd}(y)|^n.
$$

These are the row-coordinate versions of the translation adjoint and its
modulus in Godement–Jacquet, *Zeta Functions of Simple Algebras* (1972),
§13, printed pp. 176–179 (PDF pp. 186–189). The retained source is
`godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
