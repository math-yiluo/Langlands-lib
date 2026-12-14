# Trace class from bounds on truncated squares

`KPBoundedCutoffSquares` expresses a uniform bound along a filter for the real parts of the traces of
$$
 (R_i A)^* (R_i A).
$$
The squares must eventually be trace class. The criterion is intended for truncations $R_i$ of operators on the automorphic quotient, and allows any family of bounded operators converging strongly to the identity along a nontrivial filter.

## Passing the estimate to the limit

For each finite subset of a Hilbert basis, the sum of the squared norms of $R_i A$ on these vectors converges to the corresponding sum for $A$. The trace formula in that basis identifies the full sum for $R_i A$ with the real part of the trace above. Absolute convergence follows from `operatorTraceBasis`, so the same upper bound holds for every finite sum. It survives the limit, giving square summability for $A$ and hence `KPBoundedCutoffSquares.isHilbertSchmidt`.

Now take bounded $P,Q$ and a product $BC$ with $QCQ=CQ$. If the bound holds for $BQ$ and $CQ$, then
$$
 PBCQ=P(BQ)(CQ)
$$
is trace class by the Hilbert–Schmidt product theorem and the ideal property. `kpTraceClass_of_cutoff_products` extends this conclusion by linearity to the span of such products.

## Application to the covering quotient

Suppose both families of local embeddings commute with the pure archimedean subgroup. For the twisted embeddings this follows from `finite_commute_pureArch`. Take $P$ to project to the genuine discrete outside level, and $Q$ to impose the additional inside level. `KPTraceCoverData.genuineArchKernel_level` proves $QCQ=CQ$ for the integrated action of any integrable archimedean kernel. Indeed an archimedean translation preserves the outside space by `kpGenuineOutsideSpace_map` and preserves the inside fixed vectors by commutation. The weighted orbit is integrable by isometry, continuity and second countability, and its integral belongs to the closed joint level.

`KPTraceCoverData.genuineLevelTraceClass_of_cutoff` now applies the span result at each family of open inside subgroups. The factorization in the span and the uniform bounds for the projected factors are hypotheses and may depend on the inside level. This argument supplies a criterion for `KPGenuineLevelTraceClass` and leaves the estimates for specific kernels open.
