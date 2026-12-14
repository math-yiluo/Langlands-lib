# Selecting an irreducible subspace by a minimal projection

`kpDiscreteFixedSpaceOccurrence` proves the [fixed-space occurrence
statement](KPDiscreteFixedSpaceOccurrenceStatement.md).
Let \(V=E^K\) and let \(A\) be the star algebra generated on \(V\) by
compressions of the \(B\)-action. Unitarity makes the image of the
\(H\)-action closed under adjoints. As it commutes with the \(B\)-action,
it preserves \(V\). The restrictions to \(V\) commute with \(A\) by
`cornerOp_mul_comm`. Joint irreducibility on \(V\) follows from
`eq_bot_or_eq_top_of_invariant` in `FixedVectorOperatorAlgebra`.

## The projection

The finite-dimensional algebra \(A\) is closed in operator norm. It is
prime by `closure_prime` applied to the two commuting actions on \(V\).
For \(n=\dim A\), the standard polynomial of degree \(2n+1\) vanishes
on \(A\) by alternation. Thus `exists_minimal_projection` and
`corner_eq_smul` in `OperatorAlgebraFiniteOrbit` give a nonzero
self-adjoint projection \(p\in A\) for which \(pap\in\mathbb C p\) for
all \(a\in A\).

Define \(W\subseteq E\) by the equation \(p P_V x=x\), using the
orthogonal projection to \(V\) and the inclusion into \(E\). This is a
closed subspace of \(V\), where its defining equation becomes \(px=x\).
It contains the image of \(p\), so it is nonzero. Commutation with \(p\)
shows that the \(H\)-action preserves \(W\).

## Irreducibility and coefficients

Given a closed \(H\)-invariant \(Q\subseteq W\), put
\[
 R=\{v\in V : pav\in Q\text{ for all } a\in A\}.
\]
This is an intersection of closed subspaces. It is stable under \(A\) by
multiplication and under \(H\) by commutation. Since \(pap\) is scalar on
\(W\), we have \(Q\subseteq R\). If \(R=0\) this gives \(Q=0\). If
\(R=V\), taking \(a=1\) gives \(W\subseteq Q\).

Finally for \(x,y\in W\), the coefficient of \(\pi(b)\) equals the
coefficient of its compression \(a\) to \(V\) and hence that of \(pap\)
because \(p\) is self-adjoint and fixes both vectors. This yields the
stated coefficient identity with the scalar determined by \(pap\).
