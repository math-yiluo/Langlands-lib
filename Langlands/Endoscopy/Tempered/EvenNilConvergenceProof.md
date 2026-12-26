# Proof of convergence in even orthogonal type

`Langlands.Endoscopy.EvenOrthogonal.evenNilConvergence` proves
`EvenNilConvergenceStatement`. It applies the filtration criterion to the
rational matrix realization and then constructs compatible quotient data.

Equip the matrix algebra with the entrywise sup norm, submultiplicative by
the ultrametric inequality. Transpose is a continuous linear map reversing
products, and `EvenLowerRank.gram_unit` makes the Gram matrix a unit.
Determinants in the isometry equation satisfy $\det(g)^2=1$. Continuity
excludes $-1$ near the identity, so there the equation alone characterizes
membership in the special orthogonal group. Thus `isometryExponential` gives
the local exponential chart in `EvenOrthogonal.NilConvergence.chart`.

Use `skewGrading` for the nilpotent matrix $x$ and the symmetric Gram matrix.
Its eigenspaces are independent and span the coordinate space. They pair to
zero unless the weights are opposite, so `evenGradedCompact` supplies a
compact quotient by the filtration stabilizer. Since $x$ raises each weight
by two, it belongs to the second filtration step. Transposing products shows
that commutators preserve the skew subspace, and `evenTrace` gives
nondegeneracy of its trace pairing. Apply `filteredDensity` to obtain the
commutator lifts and conjugation density.

The action and group properties come from `evenAction`, including right
invariance of the given Haar measure. The stabilizer is closed by continuity
of the action. With the chart, filtration and density above, `filteredConvergence`
gives integrability and the distribution formula for any compatible measures
as in the statement. Finally choose Haar measure on the stabilizer. It is
right invariant by `evenOrbit`, hence `compatibleMeasureExists` supplies a
quotient measure. Applying the universal conclusion to these measures gives
all the data in `Generic.QuotientOrbital`.

Three auxiliary theorems of the namespace
`Langlands.Endoscopy.EvenOrthogonal.NilConvergence` are public:
`NilConvergence.comm` (the skew subspace `lieSpace m d` is closed under
commutators), `NilConvergence.nondegenerate` (its trace pairing is
nondegenerate in characteristic zero) and `NilConvergence.chart` (the local
exponential chart at the identity of `evenPoints m d`, sending $0$ to $1$ and
given by the matrix exponential, over any nonarchimedean local field of
characteristic zero).
