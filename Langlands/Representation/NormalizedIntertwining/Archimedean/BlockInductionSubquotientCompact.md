# Compact slices and transfer of archimedean block induction

`CompactSections s V f` records smoothness, left unipotent invariance,
right compact finiteness, and membership of every compact slice of `f` in
the product span `leviSpan V`. These conditions adapt the compact picture in
Wallach, *Real Reductive Groups I* (1988), Lemma 5.2.2, pp. 140–141, to a
family of scalar coefficient spaces.

For a source satisfying `CompactSections s U f`, let `T` be a linear operator
on Levi functions that commutes with right translation by the compact Levi
subgroup on `leviSpan U`. The operator `compactTransfer` applies `T` to the
slice at the smooth compact factor of a group element. It evaluates the
resulting slice at the Levi part of the parabolic factor and restores the
inducing character. Comparing two parabolic-compact decompositions reduces to
a compact Levi translation. This gives `slice_compactTransfer` and
`compactTransfer_rightTranslation`. The compact orbit of the extension lies in
the linear image of the source compact orbit span.

To establish `CompactSections s V` for the transferred function, assume that
`T` takes `leviSpan U` into `leviSpan V` and that every function in each
target coefficient space `V i` is smooth. Interpolation on the
finite-dimensional span of the source compact orbit expresses the extension
using finitely many transformed slices. Each such slice belongs to
`leviSpan V`, so its evaluation on the smooth Levi part is a finite sum of
products of smooth functions. The resulting extension is smooth.

For right differentiation, decompose a matrix direction into a block upper
triangular direction and a skew-adjoint direction. The parabolic derivative
formula at the identity consists of the derivative of the inducing character
and the sum of right derivatives in the diagonal block coordinates. The
skew-adjoint derivative lies in the finite-dimensional compact orbit span.
Right translation gives the formula at an arbitrary compact argument with
the direction conjugated by that argument. This proves closure of
`CompactSections` under right derivatives when each coefficient space consists
of smooth functions and is derivative-stable. For derivative-stable spaces
`U i` contained in the respective inducing blocks' subspaces `(A i).KFinite`,
`CompactSections.mem_inducedKFinite` derives membership in `inducedKFinite A s`
by iterating this closure and using the decomposition at arbitrary group
elements.

The same formulas compare differentiation before and after transfer. Compact
equivariance gives equality on skew-adjoint directions, and the inducing
character terms cancel by linearity in parabolic directions.
`slice_compactTransfer_derivative` then places the slice of the difference
in a product span whenever `DerivativeError` puts each diagonal block
commutator in that span. In the block subquotient application, the only
coefficient commutator is at the selected coordinate.
