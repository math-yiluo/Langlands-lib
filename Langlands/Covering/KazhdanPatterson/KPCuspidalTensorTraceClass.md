# Trace class from a single cuspidal finite factor

`Langlands.TraceFormula.kpCuspidalTensorTraceClass` proves
`KPCuspidalTensorTraceClassStatement`. Let $F$ be a number field and $n>0$.
Use the positive quotient, rational parabolic data and normalized Haar measures
of the general linear trace formula, including the right invariance assumption
on the Haar measure of the norm-one subgroup. Let $S$ be a finite set of finite
places and $v\in S$. Take the tensor `GlobalizationTensor.fullTest` of a smooth
compactly supported archimedean kernel, Schwartz–Bruhat functions at $S$ and
the characteristic function of the integral subgroup elsewhere. Suppose the
factor at $v$ has vanishing constant terms. Then the tensor is integrable and
its integrated operator on the full positive quotient is trace class with image
in the cuspidal subspace.

This internal result separates the analytic argument of
`GeneralLinearTensorSimpleTraceFormulaReduction` from the geometric expansion.
The proof uses the tensor construction of `GlobalizationFiniteTest`.

1. For any archimedean kernel with this finite factor, two-block vanishing
   at $v$ implies adelic radical vanishing for every proper rational parabolic
   by `generalLinearRadicalIntegralVanishing`. Applied to the original tensor,
   `groupSchemeCuspidalImage` gives the assertion about the image.
2. Use `CompactSmoothAdelicGLTest.exists_eq_sum_convolution_subgroupIndicator`
   with the Haar measure transported through the adelic matrix isomorphism to
   write the tensor as a finite sum of convolutions. The left factors have a
   compact open subgroup indicator at the finite adeles. Every right factor
   retains the original finite test, hence the radical vanishing just proved.
3. Both factors give Hilbert–Schmidt operators on the cuspidal space by
   `generalLinearTensorCuspidalHilbertSchmidt_of_pos`. Therefore
   `groupSchemeFullL2TraceClass` gives trace class of each convolution on the
   full space. Summing the integrable weights and their integrated operators
   finishes the proof.
