# The common image of operators of fixed left type

`TypeImage.Statement` is an auxiliary adelic result for the restriction
to fixed compact types in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.7.3, pp. 1231–1232, in particular
the matrix coefficient argument for (6).

Let \(j:K\to M(\mathbb A_F)\) be a group homomorphism and \(\tau\) a
finite-dimensional compact type on \(K\). In the application \(K\) is
the chosen compact subgroup. The statement permits an arbitrary
topological group \(K\). Let \(E\) be the linear span of the matrices
\(\tau(l)\), with \(K\) acting by left multiplication. In the notation
of the module, `matrixSpan` is \(E\) and `gen` is \(l\mapsto\tau(l)\)
with codomain restricted to \(E\).

For an adelic omega representation \(\pi\), `copies` is the space of
linear maps \(u:E\to V_\pi\) satisfying
\[
 u(\tau(kl))=\pi(j(k))\,u(\tau(l))\qquad(k,l\in K).
\]
These are precisely the intertwiners since the displayed matrices span
\(E\). Assume this space has finite dimension \(m\). Then there is a
single subspace of the test-generated core, of dimension at most \(m\),
containing the ranges of the twisted operators of all tests belonging
to the left type span of \(\tau\). The span here is the sum of the images
of all intertwiners from \(\tau\) into functions under left translation.

The reason for using \(E\) is that any linear relation on the type
matrices also holds on left translates of such a test. Left invariance
of Haar measure transfers that relation to the orbit of each integrated
vector. This gives an intertwiner whose value at the identity matrix
is the vector. The bound concerns one representation and one type.
Uniform estimates across representations require further input.
