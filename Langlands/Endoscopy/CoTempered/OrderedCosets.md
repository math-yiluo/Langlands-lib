# Testing opposite induction on a single double coset

`OrderedCosetsStatement` is an internal reduction for the deformation of the two
operators in the co-tempered comparison. It gives a way to verify
`OrderedTorus.Tests` using the fixed-vector model of smooth induction.

Write \(Q\) for the opposite parabolic in a rational realization and \(M\)
for its Levi. Fix smooth \(M\)-representations \(A,B\) and identifications
of \(X,Y\) with their normalized inductions from \(Q\). The two maps
\(f,k:X\to Y\) are equivariant. In `OrderedCosets.Pair` the source varies
by unramified twists of \(A\). The target varies by twists of \(B\) through
a common parameter map \(w\) fixing the trivial character.

For each map, `AtOne` asks for a family of intertwiners between those
inductions. At the trivial character it must give the prescribed map on
evaluation at the group identity for every input. For each compact open \(H\)
and \(x\in G\), take a section supported on \(QxH\) with value \(v\) at
\(x\) independent of the parameter. The value must be fixed under the
corresponding subgroup of \(Q\) for every parameter, using the inducing
action `action` including the half-modular factor. After applying the
intertwiner, evaluation at the identity followed by any algebraic linear
functional must be continuous at the trivial character.

The conclusion supplies a common compact open \(K\) with \(G=QK\). Both
central value identities then hold on \(K\), and the weak continuity tests
hold at every point of \(K\) for every section family constant on restriction
to \(K\). The reduction is motivated by the finite decomposition of
right \(H\)-invariant sections over \(Q\backslash G/H\) and by right translation.
The statement leaves the construction of the two families and their
single-coset estimates as hypotheses.
