# Separation of ordinary characters of unitary representations

`globalLeftTranslateTest` is left translation on the smooth compactly
supported functions on the full real group. The translated test
\(f_z(g)=f(z^{-1}g)\) integrates in a representation \(\pi\) to
\(\pi(z)\pi(f)\), by left invariance of Haar measure.

`globalCharacter_linearIndependent_of_pairwise_inequivalent` proves that
a finite linear relation of ordinary distribution characters of pairwise
inequivalent irreducible unitary representations has zero coefficients.
The representations must admit global characters. Apply the relation to
all left translates of a fixed test function \(f\). The theorem
`operatorTrace_comp_eq_zero_of_sum_eq_zero` separates the resulting
translated traces. The theorem `unitaryTraceDetection` then forces each
coefficient-weighted integrated operator to be zero. In each representation
some smooth compactly supported test has a nonzero integrated operator,
since these tests detect the continuous matrix coefficient of a nonzero
vector with itself, which has positive value at the identity.
