# Whittaker-normalized reversal on the terminal quotient

The comparison uses the open-cell map of `CuspidalOpenCellStatement`
and the choice of open-cell representatives in `CuspidalSpanningStatement`.
Let \(W\) be a paired word of \(k=2a\) cuspidal classes of equal rank,
\(B\) its block shape and \(m=k-1\). Write \(I\) for its normalized
induction and \(J\) for the induction in reversed order. Equal ranks give
\(B^{\mathrm{rev}}=B\), and the reversed word also has symmetric shape.
No restriction on repetitions or ordering enters the argument.

## Fixing both operators

For the given invariant additive character, `cuspidalNormalization`
supplies an action \(A\) on the inducing tensor and two tests for
Whittaker invariance. Let \(R\) denote `W.reverseTensor`.
`twist_reverse_tensor` gives the Levi intertwining law for
\(R A R^{-1}\) on the reversed tensor. The compatibility of the pinned
twist with the parabolics and the half moduli comes from `glChain`.
Applying `Matches.lift_induced` in both orders gives invertible
intertwiners \(S,T\) for the pinned twist. Applying the two pullback
formulas at the identity gives
\[
 (S f)(1)=A(f(1)),\qquad (T g)(1)=R A R^{-1}(g(1)).
\]
These are the two tests, so every Whittaker functional on each induction
is fixed by its corresponding operator. Both evaluations use the same
choice of \(A\).

## Surjectivity and the sign

Use `W.induced_finite` and \(S\) to form the pinned complex \(Z\) of
\(I\). The open-cell comparison supplies a group intertwiner \(j\) from
\(J\) into the term at `B.cuts`. It intertwines \(T\) with the unsigned
action there and its image contains every section with `W.OpenValues`.
This means that each Jacquet value has a representative in \(I\)
supported on the open double coset. The representative can depend on
the point where the section is evaluated.

Write \(\iota\) for insertion of that term in degree \(m\), and \(p\)
for the projection to the quotient by incoming boundaries. Since \(I\)
is itself the cuspidal induction, `W.isInduced` gives the required support
for `GLComplex.termProjection_surjective_of_uniform`. Every quotient
class lifts along \(p\iota\) because the other terms in degree \(m\)
vanish by `GLComplex.other_term_subsingleton`. Apply the spanning result with this
vanishing to replace the lift by a section with `W.OpenValues` having
the same image under \(p\iota\). Lifting once more along \(j\) proves
that \(p\iota j\) is surjective.

`GLComplex.compare_reversed` now applies. It uses equality of the
finite-length classes to turn this specific surjection into an
isomorphism, and takes its inverse \(e\). The signed action preserves
boundaries and acts on the inserted term by the unsigned action times
its orientation sign. With \(U_m\) the signed operator this gives
\[
 e(p(U_m x))=(-1)^m(-1)^{k/2}\,T(e(p(x))).
\]
Since \(k/2=a\), this is the scalar in `CuspidalReversalStatement`.
