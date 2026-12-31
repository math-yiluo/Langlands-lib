# Evaluation kernels in ordered induction by stages

This is a consequence of normalized induction in stages, used to study
supports after grouping adjacent columns in the Jacquet filtration of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §4.3, pp. 84–86.

For a refinement of a shape $M$ by the original ordered blocks of $B$,
`orderedRefinementInductionEquiv_kernel` identifies the kernel of evaluation
at the identity in the outer induced representation. In the original
induction it consists of the sections vanishing on the parabolic of $M$.
Indeed, covariance propagates a zero outer value to the whole parabolic.
The forward formula for induction in stages then gives zero after inner
evaluation at one. Conversely the inverse formula evaluates the inner
section at any Levi element using the original section on its block
diagonal embedding, with an inverse half-modulus factor. All these values
are zero under the stated vanishing assumption.

`orderedRefinementTensorInductionEquiv_kernel` carries this equality to
the model whose outer coefficients are a tensor of inner inductions.
The change in coefficients acts on each outer value by a linear equivalence,
so its kernel at the identity is unchanged.
