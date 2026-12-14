# Local factorization of the exceptional residue on compact-finite sections

Let $\mathcal F$ be the space of archimedean compact-finite Eisenstein
sections in `KPExceptionalResidueLocalFactorizationKFiniteStatement`.
Fix a finite place and compatible local inducing data with long integral
$I$. The theorem `kpExceptionalResidueLocalFactorizationKFiniteStatement_holds`
shows that $\mathcal F$ is spanned by the images of local intertwining maps
$T$ into $\mathcal F$ for which $\theta(Tx)=0$ whenever $Ix=0$.

The proof applies
[`kpExceptionalResidueLocalFactorizationKFinite_of_inputs`](KPExceptionalResidueLocalFactorizationKFiniteReduction.md)
with the following two results at the same universe level.

* [`kpExceptionalGlobalKernelKFinite`](KPExceptionalGlobalKernelKFiniteProof.md)
  identifies the kernel of the residue $\theta$ on $\mathcal F$ with the
  kernel of the normalized global long intertwining limit $\widetilde I$.
* [`kpEisensteinContinuationKFinite`](KPEisensteinContinuationKFiniteProof.md)
  supplies the continued intertwining family for the longest Weyl element.
  The reduction restricts this family and the given Eisenstein family to
  their common regular domain to apply the kernel comparison.

The point of passing to $\widetilde I$ is that its transformation laws
allow the local Jacquet module criterion in the reduction to give
$\widetilde I(Tx)=0$ for $x\in\ker I$. Since $Tx$ belongs to $\mathcal F$,
the kernel comparison gives $\theta(Tx)=0$. Thus the maps used in the
[finite-place spanning argument](KPPlaceSplitKFinite.md) satisfy the
required vanishing condition.
