# Detecting radical coinvariants after restricting to a subgroup

Let \(N\) be a subgroup of \(G\) and let \(P\) normalize the subgroup
\(U\). Assume each \(g\) is a product \(pn\). If the \(U\)-coinvariants
of an irreducible \(G\)-representation are nonzero, the quotient map
has nonzero image on every nonzero \(N\)-invariant subspace.

The kernel of the quotient map is stable under \(P\). If it contains
the given subspace, \(N\)-invariance and the product decomposition
imply that it contains the whole \(G\)-orbit of the subspace.

`coinvariantKernelCore` is the intersection of all inverse images of
the kernel under the action of group elements. It consists of the
vectors whose translates are all killed and is the largest invariant
subspace contained in that kernel. By irreducibility it must be the
whole representation if it contains the given subspace. Surjectivity
of the quotient map then contradicts the nonzero coinvariants.
