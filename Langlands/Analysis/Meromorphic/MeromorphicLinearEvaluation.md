# Continuity of linear evaluations of scalar meromorphic families

Let \(V\) be a complex vector space whose additive uniform topology is
Baire, with its Borel measurable space. Suppose each \(v\in V\) has an
associated scalar meromorphic function \(F_v\) on \(\mathbb C^n\), with a
common open dense holomorphy domain \(U\). Assume that evaluation
\(v\mapsto F_v(z)\) is continuous and complex-linear on a nonempty open
patch of parameter space. Then `meromorphicLinearEvaluation` gives a
continuous linear form with value \(F_v(t)\) at each \(t\in U\).

The scalar identity theorem extends the addition and scalar multiplication
identities from the patch to \(U\). The theorem
`scalarMeromorphicSliceMeasurability` extends Borel measurability of each
evaluation from the patch to \(U\).

For the remaining continuity argument, let \(L\) be one such Borel
linear form and fix \(\epsilon>0\). The preimages of the balls of radius
\(\epsilon/2\) centered in a countable dense subset of \(\mathbb C\)
cover \(V\). Some preimage \(S\) is nonmeagre, since \(V\) is Baire.
Its Borel property gives an open set \(B\) whose membership agrees with
that of \(S\) on a residual set. Choose \(a\in B\). For all \(z\) in
a neighborhood of zero, \(a\in B\cap(-z+B)\). Translation preserves
residual sets and the intersection is open, so there is an \(x\) in
that intersection with both \(x\) and \(z+x\) in \(S\). The two values
\(L(x)\) and \(L(z+x)\) lie in the same ball, so their difference
\(L(z)\) has norm less than \(\epsilon\). This proves continuity at zero,
which gives continuity everywhere by linearity.
