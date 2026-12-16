# A flatness criterion from divided differences

`Langlands.CommutativeAlgebra.DividedDifferenceFlatStatement` is a derived
algebraic criterion for applications to polynomial invariants of reflection
groups. It isolates the part of the argument using only differences, finite
averaging and the equational criterion `Module.Flat.iff_forall_isTrivialRelation`.
This module states the criterion.

Let a finite group \(G\) act by ring automorphisms on a domain \(S\) in which
\(|G|\) is a unit. An algebra map identifies \(A\) with the invariant ring.
`FaithfulSMul` supplies injectivity, `SMulCommClass` ensures the image is fixed
and `Algebra.IsInvariant` puts every fixed element in the image. Suppose that
for each member \(g\) of a generating set there is a nonzero \(a_g\) dividing
\(x-gx\) for every \(x\). A single natural number valued function on \(S\)
must strictly decrease on passing from \(x\) to \((x-gx)/a_g\) whenever
this quotient is nonzero. The assertion is that \(S\) is flat over \(A\).
For a linear reflection, the motivating divisor is a linear form cutting out
its fixed hyperplane, and ordinary total degree decreases upon division.

To see the origin of the criterion, fix \(f_i\in A\) and consider vectors
\(x\in S^n\) satisfying \(\sum_i f_i x_i=0\). The objective is to put each
such vector in the \(S\)-span of relations over \(A\). Each divided difference
of a relation is again a relation by cancellation. Induction on a common
bound on the degrees of the nonzero entries therefore gives membership of
\(x-gx\) in that span for every generator. Stability of the span under the
group extends this to every element. The sum of the translates of \(x\) is
invariant and hence comes from an \(A\)-relation. Adding the differences
and using invertibility of the order gives the desired span condition, the
equational criterion for flatness.
