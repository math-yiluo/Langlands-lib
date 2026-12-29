# Hecke words on the adelic covering kernel

At places outside $V$, assume the tame splitting exists. Fix local
parameters $\varpi_w$ for defining the standard tests. A letter consists
of a place $w$, a generator index and a flag selecting the test or its
adjoint. With $j_w$ the twisted adelic embedding, $b$ the corresponding
`kpTraceWordTest` and $\mu_w$ Haar in the tame topology, the operation
on a function $k$ is

$$
  k(z)\longmapsto \int b(y) k(j_w(y)^{-1}z)\,d\mu_w(y).
$$

`tameWordKernel` iterates this operation by `kpTraceInsertWord`, with the
first letter acting on the result of the tail. `tameWordKernel.spec`
proves that continuous compactly supported kernels stay in that class,
and that anti-genuineness is preserved. The embedding is continuous by
`traceLocalEquiv_embedding` and `traceLocalHomeomorph`. The test and
covariance lemmas for `kpTraceInsertWord` then apply. The integrated
identity uses the word induction of `KPLabelConvolutionWordProof`, since
the letters agree with those of `tameWordOperator`, including the Haar
measures and the order of composition.

For nonempty $V$, positive $r$ in rank $r+1$, Mezo's first assumption
and anti-genuine selected tests, `tameWordOperator_fullTraceTest` applies
this result to `selectedAdelicKernel`. The resulting integral has the
same two Haar factors as `fullTraceTest_integral`, independently of the
word. The measure on the automorphic quotient is finite and right
invariant throughout the operator identities.
