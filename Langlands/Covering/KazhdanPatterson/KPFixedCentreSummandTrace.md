# The central tensor trace on a discrete summand

`kpSummandQuotientAction` descends the bounded action on an irreducible
subrepresentation $X$ of the automorphic $L^2$ space to the quotient by the
lifted split centre. This uses `kpL2RightAction_eq_one_of_mem_splitCentreLift`
on the ambient space and equality of vectors in a submodule.

`exists_kpSummandTensorTraceScale` fixes finitely many distinct nonarchimedean
places, local group coordinates there, measures, and a reference central
test on the quotient. It chooses local central Haar measures and a common
$c\ne 0$ before choosing the rational splitting, summand or test factors.
For the prescribed central character, the trace value of the local central
averages in the sense of `HasKPTraceValue` is

$$
c\left(\prod_p \Theta_{\rho_p}(f_p)\right)\operatorname{tr}(Y).
$$

Here the selected local models are irreducible admissible and isotypic in
$X$. At each remaining finite place the prescribed level is compact open and
the local model has a fixed line. The genuine factors are one on those levels
and supported over the underlying linear levels. At infinity the integrated
product must act by a trace-class operator $Y$ on an irreducible archimedean
subspace fixed by a finite level away from finitely many places.

The proof uses the block homomorphism `kpTestBlock`. It is continuous and
open with finite kernel. Its image agrees with that of `kpBlockCover`, so
`restrictedTensor_zero_off_kpBlockCover` checks the support hypothesis of
`exists_kpTensorTraceScale`. The second coordinate of `kpTraceCoverSplit`
is the quotient projection. Consequently the descended action pulls back
to the restricted right action, whose integrated trace in block coordinates
is given by `kpSummandBlockTrace`. This yields the formula without a choice
of a different scalar for each summand.
