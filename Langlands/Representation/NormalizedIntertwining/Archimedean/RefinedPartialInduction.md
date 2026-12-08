# Partial inner inductions of refined vectors

The normalized induction in stages used in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.11, groups the refined Levi factors by
coarse block. `regroup_mem_productSpan` carries this regrouping out for
algebraic tensor products realized as spans of products of functions. It
reindexes a product by the equivalence between nested block indices and
flattened block indices.

`refinedSlicePartial` fixes all but one coarse Levi coordinate in the outer
normalized slice at the identity. Its smoothness follows from smoothness
of the block inclusion and its determinant character. Differentiating
along the block exponential gives the ambient derivative along the embedded
Lie algebra direction and the derivative of the inverse determinant
character.

The embedded inner unipotent radical lies in the refined radical, and
the outer inducing character is trivial on it. The normalized inner
slice is obtained by evaluating a regrouped refined slice in all
other coordinates. These facts give the inner covariance of the partial
function. The derivative formula preserves the image of the smooth
refined induction under partial restriction, giving inner covariance
for every derivative word. Compact translations on the inner block
commute with partial restriction upon embedding them into the outer
compact group. The inner compact orbit consequently spans a subspace
of a linear image of the finite-dimensional outer compact orbit.
