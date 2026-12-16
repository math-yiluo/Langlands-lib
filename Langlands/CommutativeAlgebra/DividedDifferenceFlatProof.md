# Flatness from divided differences

`Langlands.CommutativeAlgebra.dividedDifferenceFlat` proves
`DividedDifferenceFlatStatement`. The proof derives the criterion directly
from `Module.Flat.of_forall_isTrivialRelation` and uses no classification of
groups or assumption of polynomial generators.

For a fixed finite list \(f_i\) in the base ring \(A\), let \(N\) be the
\(S\)-span of vectors obtained from relations \(\sum_i f_i b_i=0\) over
\(A\). The private lemma `trivial` writes any element of this span as a
finite linear combination and reindexes it by `Fin`. These data are precisely
a trivial relation in the equational criterion. The lemma `stable` shows by
span induction that the group preserves \(N\), since it fixes each of the
generators. Consequently `all_diff` extends membership of
\(x-gx\) in \(N\) from the given generators of the group to the whole group
by induction on subgroup closure.

For a vector \(x\) satisfying \(\sum_i f_i x_i=0\) over \(S\), the proof
inducts on a strict upper bound for the degrees of the nonzero entries.
The bound zero forces the zero vector. In the successor step, for each
generator \(g\) choose \(y_i\) with \(x_i-gx_i=a_g y_i\). The lemma
`divide` cancels the common nonzero factor \(a_g\) to show \(y\) is a
relation. Its nonzero entries satisfy the smaller bound, so \(y\in N\)
and \(x-gx\in N\).

The lemma `average` lifts the invariant sum of translates to a vector over
\(A\). Injectivity of the algebra map gives the relation over \(A\), placing
the sum in \(N\). Adding all differences produces \(|G|x\in N\).
Multiplication by the inverse of the group order finishes the induction.
