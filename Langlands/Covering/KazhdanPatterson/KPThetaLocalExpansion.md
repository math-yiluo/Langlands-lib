# Local expansion of compact-finite sections

`TensorInterpolation.Expansion` packages the one-place expansion used to
interpolate adelic sections. The local group is identified with a group \(G\)
by an isomorphism \(\Phi\). The local representation \(U\) has separating linear
evaluations \(p\mapsto p(g)\) with the right translation law. For \(f\) in the
global space \(W\), a sample \(q\in G\), and \(p\in U\), the expansion provides
a vector of \(W\) whose value on a restricted family \(b\) is
\[
 f([b[i\mapsto\Phi^{-1}q]])\,p(\Phi(b_i)).
\]
Brackets denote `coverMap`. A finite sum of vectors of this form recovers \(f\).
`Expansion.transport` changes the realization of \(U\) through an equivariant
linear equivalence, transporting both evaluations and the vectors in the sum.

## Slices and spherical vectors

With all coordinates except \(i\) fixed, summing the local vectors weighted by
the samples gives a local vector representing that slice of \(f\). If the global
function is invariant by the embedded lifted level, the action formula and
separation imply that the slice vector is fixed by its image under \(\Phi\).
Thus, when any two such fixed vectors with the first nonzero are proportional,
`Expansion.swap` shows that exchanging coordinate \(i\) between the arguments of
two invariant functions preserves the product of their values. If the first
slice is zero, both products vanish.

## Construction for the principal series

`nonempty_expansion` derives the data from `exists_finset_eq_sum_placeSection`
and the compact-finiteness lemma `placeSection_mem_infiniteCompactFinite`.
Assume the local identification respects the lifted unipotent groups and the
inducing groups, with compatible characters and half moduli as specified in
the theorem. The global transformation laws then supply unipotent invariance
and the required local torus law. Continuity of the local embedding and the
nonarchimedean group topology give an open subgroup fixing the section on the
right, since a finite-place translation has trivial infinite projection.
This gives the finite sum. Each `placeIntertwiner` term satisfies the global
inducing conditions and remains finite under the infinite compact subgroup.
Central compatibility of scalar evaluations ensures that evaluating these terms
on a restricted family gives exactly the displayed replacement formula.
