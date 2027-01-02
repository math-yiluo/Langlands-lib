# Proof of quasi-split descent from the matrix extension

`Langlands.Endoscopy.MW.matrixDescent` proves
[`MatrixDescentStatement`](MatrixDescent.md).

Take the first component $s$ of the continuous section. Every element
$(g,w)$ of the extension normalizes the kernel, so $s$ defines a continuous
homomorphism into the normalizer of the range of $R$. Compose this map
with the homomorphism $\pi$ of [`matrixOuter`](MatrixOuterProof.md). The composite has finite
image as a subgroup of the image of $\pi$. Its kernel is the preimage of
the open kernel of $\pi$ and is therefore open.

Apply the hypothesis `FiniteWeilDescent` to obtain $K$ and $t$.
The [local Weil descent theorem](WeilDescent.md) specifies three
projections for which this hypothesis holds. For any $(g,w)$ in the
extension, $gs(w)^{-1}$ belongs to the kernel by multiplication in the
extension. Thus $\pi(g)=\pi(s(w))=t(\rho(w)|_K)$. The criterion in
`matrixOuter` now gives the required equivalence for $g$. Apply
[`quasiSplitDual`](QuasiSplitDualProof.md) to $K$ and $t$ to obtain the quasi-split form and the
pinned comparisons at both field levels.

For the existence clause, use the algebraicity of the kernel and the
absence of nontrivial normal subgroups of unipotent elements. Together
with the connectedness in `MatrixLGroup`, these allow
`exists_matrixGroup` to realize the kernel by a connected reductive complex group with a closed matrix
representation. Choose a maximal torus over the separably closed field
and a split pinning by `splitPinningExistence`. The preceding argument
applies to this representation and pinning.
