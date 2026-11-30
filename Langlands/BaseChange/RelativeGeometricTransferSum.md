# Transferring the sum of relative geometric cells

`exists_relativeGeometricTransferSum` concerns the twisted distribution of the
relative Jacquet module, along a target refinement, of an unnormalized relative
induction to the ambient Levi product. That distribution lives on the target
Levi product. The theorem states that its precomposition with an induction
transfer `CT`, from the tests on the ambient Levi product to the tests on the
target one, equals a sum of twisted distributions on the ambient Levi product,
one for each relative geometric cell. It assumes the equality of normalized
twisted induction traces from associated Levi factors. This is the distribution
form of the geometric sum in Rogawski, *Trace Paley–Wiener theorem in the
twisted case*, Lemma 8.2(a).

The theorem uses the finite enumeration and refinements of
`exists_relativeGeometricInductionTrace`. For each cell, relative parabolic
induction preserves admissibility, so the induction transfer identifies that
cell's term with the trace of induction in stages. The transfer is used at
carrier universe `max v z`, since the first induction has a space of sections
with that universe. The theorem `twistedDistribution_geometricInductionStages`
then replaces the staged trace by one induction from the composed source
refinement. Both comparisons use the intertwiners induced by the original
σ-operator. Evaluating on a test function and summing gives the equality of
distributions.

`exists_relativeGeometricJacquetTraceSum` applies
`twistedDistribution_geometricSource_eq_relJacquet` to each summand. The
right side becomes the sum of the twisted distributions of the unnormalized
inductions to the ambient Levi product of the unnormalized relative Jacquet
quotients of the original coefficient, indexed by the same source
refinements; the left side is still the Jacquet distribution precomposed
with `CT`.
