# Local factorization of the exceptional residue at a finite place

`kpExceptionalResidueLocalFactorization` proves
`KPExceptionalResidueLocalFactorizationStatement`, the one-place
factorization in the argument of Kazhdan and Patterson, *Metaplectic
forms*, Theorem II.2.1, p. 118. The section space is spanned by the
ranges of local intertwiners $T$ for which $\theta \circ T$ factors
through the image of the local long intertwining integral $I$.
Equivalently, the condition on $T$ is $\theta(Tx)=0$ whenever $Ix=0$.

The proof applies `kpExceptionalResidueLocalFactorizationViaAverages`
to `kpExceptionalGlobalKernelKFinite`. The latter compares the kernels
of the Eisenstein residue and the normalized global long intertwining
limit on archimedean compact-finite sections.

In rank at least two the reduction uses this comparison to deduce
vanishing on $Tx$ for compact-finite intertwiners and $x \in \ker I$.
Averaging a smooth intertwiner against finite weights of the compact
group at infinity preserves equivariance at the finite place. For fixed
$x \in \ker I$, all these averages therefore give zero after applying
the residue. The residue commutes with the averages, so separation by
finite weights gives $\theta(Tx)=0$ for the original intertwiner.
The spanning result `kpEisensteinSections_le_iSup_range` then gives
the required inclusion. In ranks zero and one the reduction uses the
small-rank kernel and continuation theorems and the factorization of
the long residue directly.
