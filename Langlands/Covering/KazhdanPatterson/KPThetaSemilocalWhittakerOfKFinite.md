# Semilocal Whittaker factorization from compact-finite data

`kpThetaSemilocalWhittakerOfKFinite` proves the implication
`KPThetaSemilocalWhittakerOfKFinite`. Its hypotheses are finite-place isotypy
and semilocal Whittaker rank one on the archimedean compact-finite sections
(`KPThetaFiniteComponentKFiniteStatement` and
`KPThetaSemilocalWhittakerRankOneKFiniteStatement`), together with continuity
of the given residues on all smooth sections (`KPThetaResidueContinuityStatement`).
The conclusion is `KPThetaSemilocalWhittakerFactorizationStatement` on all
smooth sections. This is a reduction of the semilocal tensor argument of
Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 126.

## Transfer of rank one

The argument of `KPResidueAverageIsotypy` supplies the compact group $B$
over the standard archimedean compact and normalized Haar measure on it.
By linearity, each element of the smooth residue span is a single residue.
For a continuous weight of finite left translation span, averaging this
residue on the right gives the residue of the averaged section by
`kpExceptionalResidueCompactAverage`. The averaged section is compact-finite
by `InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage`.

Restrict the chamber identity, scalar meromorphy and residue limit to the
compact-finite sections and take the linear form $L$ supplied by rank one
there. For an intertwiner $T$ into the smooth residue span, average the
values of $T$ as above. The resulting map still intertwines every action
at a place of $S$, since each embedded local group commutes with $B$.
Its values are in the compact-finite residue span. Thus for each fixed $e$
trivial at $S$, its Whittaker functional at $e$ is a multiple of $L$.

The original and averaged values are continuous by hypothesis and
rationally invariant by `kpExceptionalResidueRationalInvariance` and
linearity of the invariance condition. Hence
`borelWhittakerCoefficient_proportional_of_finiteWeights` applies, proving
that $T$ itself gives a multiple of $L$ at $e$. This proves
`kpThetaSemilocalWhittakerRankOne_of_kFinite`.

## Tensor factorization

`kpThetaFiniteComponent_of_kFinite` transfers finite-place isotypy to the
smooth residue span. The two transferred results are precisely the inputs of
`kpThetaSemilocalWhittakerFromComponents`, which constructs the tensor
realization, local Whittaker form and scalar factors.
