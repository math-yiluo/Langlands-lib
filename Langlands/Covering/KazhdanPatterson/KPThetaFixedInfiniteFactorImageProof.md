# One tensor image for a fixed infinite factor

`kpThetaFixedInfiniteFactorImage` proves `KPThetaFixedInfiniteFactorImageStatement`
over a totally imaginary number field. Under the hypotheses of that statement,
fix the exceptional residue \(\theta\), the finite set \(S\), the local
realizations \(R\) at \(S\), and the infinite factor \(a\). There is one
intertwiner from `KPRealizationTensorSpace R` into functions on the adelic
cover. Its image lies in the span of residues of archimedean compact-finite
sections and contains \(\theta(f)\) for every such section \(f\) with factor
\(a\) that is fixed by the lifted level away from \(S\).

The proof applies `kpThetaFixedInfiniteFactorImage_of_inputs` to the global
kernel comparison `kpExceptionalGlobalKernelKFinite` and the continuation
theorem `kpEisensteinContinuationKFinite`. Together these identify the
residue kernel on compact-finite sections with the kernel of the normalized
long intertwiner. This lets the reduction descend through the local
intertwiner images at \(S\). The common infinite factor and spherical
invariance away from \(S\) give the exchange identity used in that descent
for the entire family, so the resulting map is independent of \(f\).
