# Trace class for a fixed weak central label

`KPCentralLabelTraceStatement` concerns the rank-two KP cover with twist zero.
The pure archimedean subgroup has a finite-dimensional real Lie group model
that works uniformly in the finite set of places and in the spectral data.
Take a finite set with tame complement and a nonzero finite right-invariant
quotient measure. Suppose the family of subspaces has `TraceCentralLabels`,
so its genuine discrete summands at a given real label share weak eigenvalues
for the center of the enveloping algebra. Restrict the family to the prescribed
character of the group center. Take the closed sum of its genuine discrete
summands at one label.

Use local split data and the stated topological, Haar and representation
hypotheses. On that closed sum, project to outside-level invariants, apply
$A^* A$ for the integrated archimedean manifold test $A$, then apply the
finite-place Schwartz–Bruhat tests in the specified list order. Both this
operator and its extension by zero to the whole quotient Hilbert space are
trace class. The extended operator takes values in the discrete, genuine,
central-character and outside-fixed subspaces. For each member of the
restricted family, its trace weight computed with the extended operator is
unchanged by restricting the family.

This internal consequence of `KPLabelManifoldTestStatement` replaces its
evaluation hypothesis using `KPLabelChamberEvaluationStatement`. Common
weak eigenvalues pass to smooth representatives by `KPTraceCentralLabels`.
A single nonzero such representative determines a cofinite annihilating
ideal valid throughout the label, so `KPChamberIdealBoundStatement` can
supply one majorant. If all such representatives pull back to zero, the
annihilation condition is automatic.
