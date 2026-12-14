# A fixed archimedean projection for variable finite levels

Write $T$ for the integrated action of the infinite component of a tensor,
$B$ for the finite convolution and $P$ for the orthogonal projection onto
$\ker(1-T)$. Here $T$ can be any such convolution. In particular its action
on the full quotient need not be idempotent. `archCut` is $P$ and depends only
on the infinite component and its measure, once the quotient action is fixed.

`tensor_operator` identifies the adelic integral with $TB$ by transport along
the infinite and finite product decomposition and the product integration
formula. Finite translations commute with $T$ and are unitary, so they commute
with $P$. The normalized average $L$ at the finite level fixes $TB$ by the
left invariance of the finite factor. Consequently $TL$ fixes $PTB$.
The square of $TL$ is the action of a convolution of two compactly supported
continuous functions, hence trace class by
`isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum` and therefore
compact. Its fixed space is finite-dimensional by the Riesz–Fredholm theorem.
This proves `finiteDimensional_cut` with no chart hypothesis at the given level.

For an archimedean projection at a level satisfying the chart's kernel condition,
`similitudeLevelProjector_mul_tensor` gives $TLTB=TB$. Since $LTB=TB$, the
range of $TB$ already lies in the fixed space of $T$, and
`cut_eq_of_projection` gives $PTB=TB$. These two conclusions allow smaller
finite levels in the rank bound while keeping the original action where the
chart condition holds.
