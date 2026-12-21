# Proof of the archimedean scalar comparison

`archimedeanScalar` proves `ArchimedeanScalarStatement` in two steps.

First, `Action.scalar_of_local` constructs the comparison data of
`LiftScalar` with the exact Grothendieck group of continuous representations
and determinant evaluation at the chosen Weil element. `leviDeterminant`
splits the actual parameter determinant. The assumed equality for the
cocharacter of a weight turns the torus factor into evaluation on that
cocharacter. Summing the rows and columns of the common refinement and
commuting the two sums identifies the pinned classes. The local reflection
and rank-one laws now suffice for `liftScalar`.

For those laws the trivial line has determinant one and induction of the
trivial complex character has determinant $-1$ at $j$. Subtracting the
trivial line in the exact group leaves the latter determinant unchanged.
The square and fourth power from `archimedeanProduct` therefore give the
rank-one laws, including the unitary case. The pinned columns depend only
on the root type, so the same refinement works for every scale.

Finally `archimedeanDual` supplies compatible opposite presentations and
the determinant identity at every reflected pair. `complete_negatives`
chooses these presentations at all negative indices in question. Negation
is injective, and the disjointness in the initial path ensures that this
choice preserves the positive presentations. Specializing reflection at
$1/2$ gives the required local identities simultaneously for every allowed
scale. Applying the first step concludes the proof in each field.
