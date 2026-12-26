# Unweighted transfer at a branch of the diagonal model

`DiagonalModel.Branch.measure` turns a chart `P` with normalized local
models `X` into a `MeasuredBranch` at a tuple of sections. It keeps the
field, local quotient, degree, deck action, chart and models of the given
branch. The contact order of the chart evaluation with the reduced
discriminant must be at most one. The construction needs an invariant
frame, a local quotient of order prime to the characteristic, and the
two local statements `LocalFaceModelStatement` and
`SimpleBaseTransferStatement`.

This applies the unweighted part of the auxiliary place argument in
Halleck-Dubé, Lemmas 16.20–16.22, pp. 158–160, to the chart formulation
of `DiagonalBranchProduct`. For each integral regular parameter
represented by the evaluated sections, choose a toral lift and a
normalized induced model at the bottom node using `base_atPlace_nonempty`.
The homomorphism defining the action is the composition of the branch
deck action with the map of the diagonal twist. `commonMass_of_simple_counts`
uses the order bound and the two local statements to supply one nonzero
mass common to all the rows. This provides the mass field without any
separate hypothesis on the value of an orbital integral at this branch.

The construction is conditional on the two local statements. It does
not establish the full product comparison on a collection of branches.
