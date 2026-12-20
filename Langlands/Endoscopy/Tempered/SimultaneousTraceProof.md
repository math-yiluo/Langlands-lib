# Proof of the finite-stage trace calculation

`Langlands.Endoscopy.Tempered.simultaneousTrace` proves
[SimultaneousTraceStatement](SimultaneousTraceStatement.md).

## Finite reconstruction

Suppose $At=\sum_j\ell_j(At)u_j$ on a complex vector space. Form the sum
of the rank-one endomorphisms $t\mapsto (\ell_j\circ A)(t)u_j$ in
`finiteRankEnd`. Its underlying map is $A$ by hypothesis. Linearity of
`FiniteRankEnd.trace` and `FiniteRankEnd.trace_rankOne` give its trace
$\sum_j\ell_j(Au_j)$. Two elements of `finiteRankEnd` with underlying map
$A$ coincide, so every reconstruction gives the same sum. This proves
`hasFiniteTrace_of_trace` from any one finite-rank representative with
known trace.

Apply the construction with $A=R\circ\pi(p)$ and `Model.image`.
`Model.entry` identifies every diagonal summand with the corresponding
entry of `Model.block`. This proves `Model.hasFiniteTrace`. For the
scalar integral, distribute the realized test over the finite diagonal
sum. `Model.integrable` gives integrability term by term. Integrating the
sum gives exactly the sum of the block diagonal by the definition of the
block.

## Tensor calculation

`Family.tensorTrace` applies the preceding local calculations to the
distinguished, auxiliary, archimedean and additional finite places. By
`Simultaneous.trace_tensor` the matrix trace is the product of the local
matrix traces. Choose the finite-rank operators realizing these values.
`FiniteRankEnd.piTensorMap_val` and `PiTensorProduct.map_comp` identify
their tensor with the tensor of intertwiners composed with the tensor of
integrated actions. `FiniteRankEnd.trace_piTensorMap` computes its trace
as the same product. The reconstruction argument therefore applies to
this whole endomorphism as well.

For independent changes of the local blocks, apply `trace_tensor` to the
replacement family and compare each diagonal sum using the reconstruction
on that local image. Finally, under $\sigma$-finiteness of the measures,
`Integrable.fintype_prod_dep` gives integrability of the product of the
local scalar integrands. `integral_fintype_prod_eq_prod` evaluates its
integral as the product of the local integrals already computed. This last
step uses the given Haar measures throughout.

`Family.tensorTrace_of_subset` applies the operator part of
`Family.products` at the original and enlarged levels. The source is basic
at every newly inserted place. Each new factor is one by hypothesis, so
`Finset.prod_subset` equates the finite products. Substituting this equality
in `Family.tensorTrace` identifies the trace on the larger tensor with the
operator term of the original comparison test.
