# Computing the trace after pointwise insertion

`pointwiseTrace` uses the finite kernel method of `InductionTrace.inductionTrace`.
The two compact variables of the kernel entries `B` have a common right level
`J` by `InductionEntries.inductionEntries`. We work with any open subgroup `N`
contained in `J`. The zero-parameter identification `R 0` is the identity by
uniqueness of the compact model. The zero phase also removes the height
multiplier from each Levi entry.

The columns `col(k)` supplied by `InductionKernel.inductionKernel` take values
in the range of `i`, since all their entries are fixed under right translation
by `N`. Define `p(k)` on `V` by lifting `col(k) j` along `i`. On the compact
subgroup, integrate the twisting character on each right coset of the
intersection with `N`. Write `c_a` for these integrals and put `p_a = p(k_a)`
and `q_a = q(k_a)` at representatives. Then
\[
 U i = \sum_a c_a p_a q_a,\qquad W j = \sum_a c_a q_a p_a.
\]
For the first equality the proof evaluates the kernel on a fixed section at
every point and tests against every linear functional. Both the column and the
input section are constant on the relevant cosets. For the second equality
the diagonal entries `B(k,k)` have the same constancy property and their
weighted sum equals the normalized constant term. Applying the integrated Levi
action and using injectivity of `j` gives the displayed equality.

Finally, `PointwiseTrace.transfer` cycles each finite dimensional trace, moving
`q_a` across `T` by `q_a T = T' q_a`. Summing gives the required trace on `V`.
